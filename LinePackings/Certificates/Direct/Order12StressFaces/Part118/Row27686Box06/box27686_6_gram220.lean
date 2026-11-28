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
private def box27686_6_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram219_left.bind (run row27686Orientation.signs 4 0x3270437575a37031))).map Grid.toRows)
private def box27686_6_gram220_run0 : Option (Grid 12) := box27686_6_gram220_run0Rows.map Grid.ofRows
private theorem box27686_6_gram220_run0_eq : (box27686_6_gram219_left.bind (run row27686Orientation.signs 4 0x3270437575a37031)) = box27686_6_gram220_run0 := by decide +kernel

private theorem box27686_6_gram220_run : box27686_6_gram219_left.bind (run row27686Orientation.signs 4 0x3270437575a37031) = box27686_6_gram220_run0 :=
  box27686_6_gram220_run0_eq

private def box27686_6_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram220_run0 0 0 1 7 (-87423006527693) false).map Grid.toRows)
private def box27686_6_gram220_left : Option (Grid 12) := box27686_6_gram220_leftRows.map Grid.ofRows
private theorem box27686_6_gram220_left_eq : splitChild? row27686Orientation.signs box27686_6_gram220_run0 0 0 1 7 (-87423006527693) false = box27686_6_gram220_left := by decide +kernel

private def box27686_6_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram220_run0 0 0 1 7 (-87423006527693) true).map Grid.toRows)
private def box27686_6_gram220_right : Option (Grid 12) := box27686_6_gram220_rightRows.map Grid.ofRows
private theorem box27686_6_gram220_right_eq : splitChild? row27686Orientation.signs box27686_6_gram220_run0 0 0 1 7 (-87423006527693) true = box27686_6_gram220_right := by decide +kernel

private def box27686_6_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram220_left.bind (run row27686Orientation.signs 12 0x917397409140213097417031403132709143437173417031))).map Grid.toRows)
private def box27686_6_gram221_run0 : Option (Grid 12) := box27686_6_gram221_run0Rows.map Grid.ofRows
private theorem box27686_6_gram221_run0_eq : (box27686_6_gram220_left.bind (run row27686Orientation.signs 12 0x917397409140213097417031403132709143437173417031)) = box27686_6_gram221_run0 := by decide +kernel

private theorem box27686_6_gram221_run : box27686_6_gram220_left.bind (run row27686Orientation.signs 12 0x917397409140213097417031403132709143437173417031) = box27686_6_gram221_run0 :=
  box27686_6_gram221_run0_eq

private def box27686_6_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram221_run0 0 0 1 10 (134486167441727) false).map Grid.toRows)
private def box27686_6_gram221_left : Option (Grid 12) := box27686_6_gram221_leftRows.map Grid.ofRows
private theorem box27686_6_gram221_left_eq : splitChild? row27686Orientation.signs box27686_6_gram221_run0 0 0 1 10 (134486167441727) false = box27686_6_gram221_left := by decide +kernel

private def box27686_6_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram221_run0 0 0 1 10 (134486167441727) true).map Grid.toRows)
private def box27686_6_gram221_right : Option (Grid 12) := box27686_6_gram221_rightRows.map Grid.ofRows
private theorem box27686_6_gram221_right_eq : splitChild? row27686Orientation.signs box27686_6_gram221_run0 0 0 1 10 (134486167441727) true = box27686_6_gram221_right := by decide +kernel

private def box27686_6_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram221_left.bind (run row27686Orientation.signs 4 0x87a3a341a471a371))).map Grid.toRows)
private def box27686_6_gram222_run0 : Option (Grid 12) := box27686_6_gram222_run0Rows.map Grid.ofRows
private theorem box27686_6_gram222_run0_eq : (box27686_6_gram221_left.bind (run row27686Orientation.signs 4 0x87a3a341a471a371)) = box27686_6_gram222_run0 := by decide +kernel

private theorem box27686_6_gram222_run : box27686_6_gram221_left.bind (run row27686Orientation.signs 4 0x87a3a341a471a371) = box27686_6_gram222_run0 :=
  box27686_6_gram222_run0_eq

private def box27686_6_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram222_run0 0 0 1 7 (-99188796756202) false).map Grid.toRows)
private def box27686_6_gram222_left : Option (Grid 12) := box27686_6_gram222_leftRows.map Grid.ofRows
private theorem box27686_6_gram222_left_eq : splitChild? row27686Orientation.signs box27686_6_gram222_run0 0 0 1 7 (-99188796756202) false = box27686_6_gram222_left := by decide +kernel

private def box27686_6_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram222_run0 0 0 1 7 (-99188796756202) true).map Grid.toRows)
private def box27686_6_gram222_right : Option (Grid 12) := box27686_6_gram222_rightRows.map Grid.ofRows
private theorem box27686_6_gram222_right_eq : splitChild? row27686Orientation.signs box27686_6_gram222_run0 0 0 1 7 (-99188796756202) true = box27686_6_gram222_right := by decide +kernel

private def box27686_6_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram222_left.bind (run row27686Orientation.signs 17 0xa094a0848493a983807380919871847184a787a3a0739143a471a371437173417031))).map Grid.toRows)
private def box27686_6_gram223_run0 : Option (Grid 12) := box27686_6_gram223_run0Rows.map Grid.ofRows
private theorem box27686_6_gram223_run0_eq : (box27686_6_gram222_left.bind (run row27686Orientation.signs 17 0xa094a0848493a983807380919871847184a787a3a0739143a471a371437173417031)) = box27686_6_gram223_run0 := by decide +kernel

private theorem box27686_6_gram223_run : box27686_6_gram222_left.bind (run row27686Orientation.signs 17 0xa094a0848493a983807380919871847184a787a3a0739143a471a371437173417031) = box27686_6_gram223_run0 :=
  box27686_6_gram223_run0_eq

def box27686_6_gram223 : Tree 12 := .close 17 0xa094a0848493a983807380919871847184a787a3a0739143a471a371437173417031
private theorem box27686_6_gram223_checked : box27686_6_gram223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram222_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram223_run (by decide +kernel)

private def box27686_6_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram222_right.bind (run row27686Orientation.signs 28 0x81a7a1877184817487a38471a371874173a8a387879384938173987184718741974084a787a38793849390439871a471a371437173417031))).map Grid.toRows)
private def box27686_6_gram224_run0 : Option (Grid 12) := box27686_6_gram224_run0Rows.map Grid.ofRows
private theorem box27686_6_gram224_run0_eq : (box27686_6_gram222_right.bind (run row27686Orientation.signs 28 0x81a7a1877184817487a38471a371874173a8a387879384938173987184718741974084a787a38793849390439871a471a371437173417031)) = box27686_6_gram224_run0 := by decide +kernel

private theorem box27686_6_gram224_run : box27686_6_gram222_right.bind (run row27686Orientation.signs 28 0x81a7a1877184817487a38471a371874173a8a387879384938173987184718741974084a787a38793849390439871a471a371437173417031) = box27686_6_gram224_run0 :=
  box27686_6_gram224_run0_eq

def box27686_6_gram224 : Tree 12 := .close 28 0x81a7a1877184817487a38471a371874173a8a387879384938173987184718741974084a787a38793849390439871a471a371437173417031
private theorem box27686_6_gram224_checked : box27686_6_gram224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram222_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram224_run (by decide +kernel)

def box27686_6_gram222 : Tree 12 := .split 4 0x87a3a341a471a371 1 7 (-99188796756202) box27686_6_gram223 box27686_6_gram224
private theorem box27686_6_gram222_checked : box27686_6_gram222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram221_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram222_run box27686_6_gram222_left_eq box27686_6_gram222_right_eq box27686_6_gram223_checked box27686_6_gram224_checked

private def box27686_6_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram221_right.bind (run row27686Orientation.signs 10 0x847180a3879384939871a04187a375a1a471a371))).map Grid.toRows)
private def box27686_6_gram225_run0 : Option (Grid 12) := box27686_6_gram225_run0Rows.map Grid.ofRows
private theorem box27686_6_gram225_run0_eq : (box27686_6_gram221_right.bind (run row27686Orientation.signs 10 0x847180a3879384939871a04187a375a1a471a371)) = box27686_6_gram225_run0 := by decide +kernel

private theorem box27686_6_gram225_run : box27686_6_gram221_right.bind (run row27686Orientation.signs 10 0x847180a3879384939871a04187a375a1a471a371) = box27686_6_gram225_run0 :=
  box27686_6_gram225_run0_eq

private def box27686_6_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram225_run0 0 0 1 7 (-99188796756202) false).map Grid.toRows)
private def box27686_6_gram225_left : Option (Grid 12) := box27686_6_gram225_leftRows.map Grid.ofRows
private theorem box27686_6_gram225_left_eq : splitChild? row27686Orientation.signs box27686_6_gram225_run0 0 0 1 7 (-99188796756202) false = box27686_6_gram225_left := by decide +kernel

private def box27686_6_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram225_run0 0 0 1 7 (-99188796756202) true).map Grid.toRows)
private def box27686_6_gram225_right : Option (Grid 12) := box27686_6_gram225_rightRows.map Grid.ofRows
private theorem box27686_6_gram225_right_eq : splitChild? row27686Orientation.signs box27686_6_gram225_run0 0 0 1 7 (-99188796756202) true = box27686_6_gram225_right := by decide +kernel

private def box27686_6_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram225_left.bind (run row27686Orientation.signs 32 0x753253717341327073b943b9b7a852b6b375b265ba93b793b573b273a940a9b8b7a8b375b794ba81b781b398b1988793b1939873527391739731327097409140b3989873a051a041504197317031503140319840974087a375a1a47184715471a3715371437173417031))).map Grid.toRows)
private def box27686_6_gram226_run0 : Option (Grid 12) := box27686_6_gram226_run0Rows.map Grid.ofRows
private theorem box27686_6_gram226_run0_eq : (box27686_6_gram225_left.bind (run row27686Orientation.signs 32 0x753253717341327073b943b9b7a852b6b375b265ba93b793b573b273a940a9b8b7a8b375b794ba81b781b398b1988793b1939873527391739731327097409140b3989873a051a041504197317031503140319840974087a375a1a47184715471a3715371437173417031)) = box27686_6_gram226_run0 := by decide +kernel

private def box27686_6_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram226_run0.bind (run row27686Orientation.signs 21 0x753253717341327073b943b9b7a852b6b375b265ba93b793b573b273a940a9b8b7a8b375b794ba81b781))).map Grid.toRows)
private def box27686_6_gram226_run32 : Option (Grid 12) := box27686_6_gram226_run32Rows.map Grid.ofRows
private theorem box27686_6_gram226_run32_eq : (box27686_6_gram226_run0.bind (run row27686Orientation.signs 21 0x753253717341327073b943b9b7a852b6b375b265ba93b793b573b273a940a9b8b7a8b375b794ba81b781)) = box27686_6_gram226_run32 := by decide +kernel

private theorem box27686_6_gram226_run : box27686_6_gram225_left.bind (run row27686Orientation.signs 53 0x753253717341327073b943b9b7a852b6b375b265ba93b793b573b273a940a9b8b7a8b375b794ba81b781b398b1988793b1939873527391739731327097409140b3989873a051a041504197317031503140319840974087a375a1a47184715471a3715371437173417031) = box27686_6_gram226_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x753253717341327073b943b9b7a852b6b375b265ba93b793b573b273a940a9b8b7a8b375b794ba81b781b398b1988793b1939873527391739731327097409140b3989873a051a041504197317031503140319840974087a375a1a47184715471a3715371437173417031 box27686_6_gram226_run0_eq (box27686_6_gram226_run32_eq)

def box27686_6_gram226 : Tree 12 := .close 53 0x753253717341327073b943b9b7a852b6b375b265ba93b793b573b273a940a9b8b7a8b375b794ba81b781b398b1988793b1939873527391739731327097409140b3989873a051a041504197317031503140319840974087a375a1a47184715471a3715371437173417031
private theorem box27686_6_gram226_checked : box27686_6_gram226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram225_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram226_run (by decide +kernel)

private def box27686_6_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram225_right.bind (run row27686Orientation.signs 32 0x75b3b793b573b792b562b3527532b7a8b2a852b6b26592a3b573a27382735273b792ba3292a03210a9b8b7a8b2a8b265b573a2739273827352732173ba3221303210b26592a3b783b573a27352732173a94021303210b398b7948793b78398732173a05187415041973132709740914021303210b398849398732173904398715471a041703150314031327097402130321087a3a9832173904375a1a471a37153714371734170319840))).map Grid.toRows)
private def box27686_6_gram227_run0 : Option (Grid 12) := box27686_6_gram227_run0Rows.map Grid.ofRows
private theorem box27686_6_gram227_run0_eq : (box27686_6_gram225_right.bind (run row27686Orientation.signs 32 0x75b3b793b573b792b562b3527532b7a8b2a852b6b26592a3b573a27382735273b792ba3292a03210a9b8b7a8b2a8b265b573a2739273827352732173ba3221303210b26592a3b783b573a27352732173a94021303210b398b7948793b78398732173a05187415041973132709740914021303210b398849398732173904398715471a041703150314031327097402130321087a3a9832173904375a1a471a37153714371734170319840)) = box27686_6_gram227_run0 := by decide +kernel

private def box27686_6_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram227_run0.bind (run row27686Orientation.signs 32 0x75b3b793b573b792b562b3527532b7a8b2a852b6b26592a3b573a27382735273b792ba3292a03210a9b8b7a8b2a8b265b573a2739273827352732173ba3221303210b26592a3b783b573a27352732173a94021303210b398b7948793b78398732173a051874150419731))).map Grid.toRows)
private def box27686_6_gram227_run32 : Option (Grid 12) := box27686_6_gram227_run32Rows.map Grid.ofRows
private theorem box27686_6_gram227_run32_eq : (box27686_6_gram227_run0.bind (run row27686Orientation.signs 32 0x75b3b793b573b792b562b3527532b7a8b2a852b6b26592a3b573a27382735273b792ba3292a03210a9b8b7a8b2a8b265b573a2739273827352732173ba3221303210b26592a3b783b573a27352732173a94021303210b398b7948793b78398732173a051874150419731)) = box27686_6_gram227_run32 := by decide +kernel

private def box27686_6_gram227_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram227_run32.bind (run row27686Orientation.signs 21 0x75b3b793b573b792b562b3527532b7a8b2a852b6b26592a3b573a27382735273b792ba3292a03210a9b8))).map Grid.toRows)
private def box27686_6_gram227_run64 : Option (Grid 12) := box27686_6_gram227_run64Rows.map Grid.ofRows
private theorem box27686_6_gram227_run64_eq : (box27686_6_gram227_run32.bind (run row27686Orientation.signs 21 0x75b3b793b573b792b562b3527532b7a8b2a852b6b26592a3b573a27382735273b792ba3292a03210a9b8)) = box27686_6_gram227_run64 := by decide +kernel

private theorem box27686_6_gram227_run : box27686_6_gram225_right.bind (run row27686Orientation.signs 85 0x75b3b793b573b792b562b3527532b7a8b2a852b6b26592a3b573a27382735273b792ba3292a03210a9b8b7a8b2a8b265b573a2739273827352732173ba3221303210b26592a3b783b573a27352732173a94021303210b398b7948793b78398732173a05187415041973132709740914021303210b398849398732173904398715471a041703150314031327097402130321087a3a9832173904375a1a471a37153714371734170319840) = box27686_6_gram227_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0x75b3b793b573b792b562b3527532b7a8b2a852b6b26592a3b573a27382735273b792ba3292a03210a9b8b7a8b2a8b265b573a2739273827352732173ba3221303210b26592a3b783b573a27352732173a94021303210b398b7948793b78398732173a05187415041973132709740914021303210b398849398732173904398715471a041703150314031327097402130321087a3a9832173904375a1a471a37153714371734170319840 box27686_6_gram227_run0_eq (run_from_eq row27686Orientation.signs 32 21 0x75b3b793b573b792b562b3527532b7a8b2a852b6b26592a3b573a27382735273b792ba3292a03210a9b8b7a8b2a8b265b573a2739273827352732173ba3221303210b26592a3b783b573a27352732173a94021303210b398b7948793b78398732173a051874150419731 box27686_6_gram227_run32_eq (box27686_6_gram227_run64_eq))

def box27686_6_gram227 : Tree 12 := .close 85 0x75b3b793b573b792b562b3527532b7a8b2a852b6b26592a3b573a27382735273b792ba3292a03210a9b8b7a8b2a8b265b573a2739273827352732173ba3221303210b26592a3b783b573a27352732173a94021303210b398b7948793b78398732173a05187415041973132709740914021303210b398849398732173904398715471a041703150314031327097402130321087a3a9832173904375a1a471a37153714371734170319840
private theorem box27686_6_gram227_checked : box27686_6_gram227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram225_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram227_run (by decide +kernel)

def box27686_6_gram225 : Tree 12 := .split 10 0x847180a3879384939871a04187a375a1a471a371 1 7 (-99188796756202) box27686_6_gram226 box27686_6_gram227
private theorem box27686_6_gram225_checked : box27686_6_gram225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram221_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram225_run box27686_6_gram225_left_eq box27686_6_gram225_right_eq box27686_6_gram226_checked box27686_6_gram227_checked

def box27686_6_gram221 : Tree 12 := .split 12 0x917397409140213097417031403132709143437173417031 1 10 (134486167441727) box27686_6_gram222 box27686_6_gram225
private theorem box27686_6_gram221_checked : box27686_6_gram221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram220_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram221_run box27686_6_gram221_left_eq box27686_6_gram221_right_eq box27686_6_gram222_checked box27686_6_gram225_checked

private def box27686_6_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram220_right.bind (run row27686Orientation.signs 21 0x217321303210849321738091983150319140213032102173a94195414031213032102173914353714371))).map Grid.toRows)
private def box27686_6_gram228_run0 : Option (Grid 12) := box27686_6_gram228_run0Rows.map Grid.ofRows
private theorem box27686_6_gram228_run0_eq : (box27686_6_gram220_right.bind (run row27686Orientation.signs 21 0x217321303210849321738091983150319140213032102173a94195414031213032102173914353714371)) = box27686_6_gram228_run0 := by decide +kernel

private theorem box27686_6_gram228_run : box27686_6_gram220_right.bind (run row27686Orientation.signs 21 0x217321303210849321738091983150319140213032102173a94195414031213032102173914353714371) = box27686_6_gram228_run0 :=
  box27686_6_gram228_run0_eq

private def box27686_6_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram228_run0 0 0 1 10 (134486167441727) false).map Grid.toRows)
private def box27686_6_gram228_left : Option (Grid 12) := box27686_6_gram228_leftRows.map Grid.ofRows
private theorem box27686_6_gram228_left_eq : splitChild? row27686Orientation.signs box27686_6_gram228_run0 0 0 1 10 (134486167441727) false = box27686_6_gram228_left := by decide +kernel

private def box27686_6_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram228_run0 0 0 1 10 (134486167441727) true).map Grid.toRows)
private def box27686_6_gram228_right : Option (Grid 12) := box27686_6_gram228_rightRows.map Grid.ofRows
private theorem box27686_6_gram228_right_eq : splitChild? row27686Orientation.signs box27686_6_gram228_run0 0 0 1 10 (134486167441727) true = box27686_6_gram228_right := by decide +kernel

private def box27686_6_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram228_left.bind (run row27686Orientation.signs 6 0x632060525041527375a13210))).map Grid.toRows)
private def box27686_6_gram229_run0 : Option (Grid 12) := box27686_6_gram229_run0Rows.map Grid.ofRows
private theorem box27686_6_gram229_run0_eq : (box27686_6_gram228_left.bind (run row27686Orientation.signs 6 0x632060525041527375a13210)) = box27686_6_gram229_run0 := by decide +kernel

private theorem box27686_6_gram229_run : box27686_6_gram228_left.bind (run row27686Orientation.signs 6 0x632060525041527375a13210) = box27686_6_gram229_run0 :=
  box27686_6_gram229_run0_eq

private def box27686_6_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram229_run0 0 0 3 7 (-24372421880738) false).map Grid.toRows)
private def box27686_6_gram229_left : Option (Grid 12) := box27686_6_gram229_leftRows.map Grid.ofRows
private theorem box27686_6_gram229_left_eq : splitChild? row27686Orientation.signs box27686_6_gram229_run0 0 0 3 7 (-24372421880738) false = box27686_6_gram229_left := by decide +kernel

private def box27686_6_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram229_run0 0 0 3 7 (-24372421880738) true).map Grid.toRows)
private def box27686_6_gram229_right : Option (Grid 12) := box27686_6_gram229_rightRows.map Grid.ofRows
private theorem box27686_6_gram229_right_eq : splitChild? row27686Orientation.signs box27686_6_gram229_run0 0 0 3 7 (-24372421880738) true = box27686_6_gram229_right := by decide +kernel

private def box27686_6_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram229_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_6_gram230_run0 : Option (Grid 12) := box27686_6_gram230_run0Rows.map Grid.ofRows
private theorem box27686_6_gram230_run0_eq : (box27686_6_gram229_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_6_gram230_run0 := by decide +kernel

private theorem box27686_6_gram230_run : box27686_6_gram229_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_6_gram230_run0 :=
  box27686_6_gram230_run0_eq

def box27686_6_gram230 : Tree 12 := .close 1 0x3174
private theorem box27686_6_gram230_checked : box27686_6_gram230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram229_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram230_run (by decide +kernel)

private def box27686_6_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram229_right.bind (run row27686Orientation.signs 32 0x61a5a27376a2a6212130321061a5a2732173a6212130321061a52173a62121303210a27321303210217321303210217370322130321063525273217361522130321087a375a32173a371))).map Grid.toRows)
private def box27686_6_gram231_run0 : Option (Grid 12) := box27686_6_gram231_run0Rows.map Grid.ofRows
private theorem box27686_6_gram231_run0_eq : (box27686_6_gram229_right.bind (run row27686Orientation.signs 32 0x61a5a27376a2a6212130321061a5a2732173a6212130321061a52173a62121303210a27321303210217321303210217370322130321063525273217361522130321087a375a32173a371)) = box27686_6_gram231_run0 := by decide +kernel

private def box27686_6_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram231_run0.bind (run row27686Orientation.signs 5 0x61a5a27376a2a6212130))).map Grid.toRows)
private def box27686_6_gram231_run32 : Option (Grid 12) := box27686_6_gram231_run32Rows.map Grid.ofRows
private theorem box27686_6_gram231_run32_eq : (box27686_6_gram231_run0.bind (run row27686Orientation.signs 5 0x61a5a27376a2a6212130)) = box27686_6_gram231_run32 := by decide +kernel

private theorem box27686_6_gram231_run : box27686_6_gram229_right.bind (run row27686Orientation.signs 37 0x61a5a27376a2a6212130321061a5a2732173a6212130321061a52173a62121303210a27321303210217321303210217370322130321063525273217361522130321087a375a32173a371) = box27686_6_gram231_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x61a5a27376a2a6212130321061a5a2732173a6212130321061a52173a62121303210a27321303210217321303210217370322130321063525273217361522130321087a375a32173a371 box27686_6_gram231_run0_eq (box27686_6_gram231_run32_eq)

private def box27686_6_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram231_run32 0 0 1 7 (-75657216299185) false).map Grid.toRows)
private def box27686_6_gram231_left : Option (Grid 12) := box27686_6_gram231_leftRows.map Grid.ofRows
private theorem box27686_6_gram231_left_eq : splitChild? row27686Orientation.signs box27686_6_gram231_run32 0 0 1 7 (-75657216299185) false = box27686_6_gram231_left := by decide +kernel

private def box27686_6_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram231_run32 0 0 1 7 (-75657216299185) true).map Grid.toRows)
private def box27686_6_gram231_right : Option (Grid 12) := box27686_6_gram231_rightRows.map Grid.ofRows
private theorem box27686_6_gram231_right_eq : splitChild? row27686Orientation.signs box27686_6_gram231_run32 0 0 1 7 (-75657216299185) true = box27686_6_gram231_right := by decide +kernel

private def box27686_6_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram231_left.bind (run row27686Orientation.signs 23 0x63b8b39898b686a5a693a9839873857398716321a9409740961087a3a0739143a471a37153714371974170316021))).map Grid.toRows)
private def box27686_6_gram232_run0 : Option (Grid 12) := box27686_6_gram232_run0Rows.map Grid.ofRows
private theorem box27686_6_gram232_run0_eq : (box27686_6_gram231_left.bind (run row27686Orientation.signs 23 0x63b8b39898b686a5a693a9839873857398716321a9409740961087a3a0739143a471a37153714371974170316021)) = box27686_6_gram232_run0 := by decide +kernel

private theorem box27686_6_gram232_run : box27686_6_gram231_left.bind (run row27686Orientation.signs 23 0x63b8b39898b686a5a693a9839873857398716321a9409740961087a3a0739143a471a37153714371974170316021) = box27686_6_gram232_run0 :=
  box27686_6_gram232_run0_eq

def box27686_6_gram232 : Tree 12 := .close 23 0x63b8b39898b686a5a693a9839873857398716321a9409740961087a3a0739143a471a37153714371974170316021
private theorem box27686_6_gram232_checked : box27686_6_gram232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram231_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram232_run (by decide +kernel)

private def box27686_6_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram231_right.bind (run row27686Orientation.signs 32 0x632161902130321063b996b8b39898b686a561a5a693a983857321739043607276329671537197419831403176216321a9402130321086b961a587a375a32173a0739853954391439043763287a175a196718571a4715471a371637153714371974197317031a621762121303210))).map Grid.toRows)
private def box27686_6_gram233_run0 : Option (Grid 12) := box27686_6_gram233_run0Rows.map Grid.ofRows
private theorem box27686_6_gram233_run0_eq : (box27686_6_gram231_right.bind (run row27686Orientation.signs 32 0x632161902130321063b996b8b39898b686a561a5a693a983857321739043607276329671537197419831403176216321a9402130321086b961a587a375a32173a0739853954391439043763287a175a196718571a4715471a371637153714371974197317031a621762121303210)) = box27686_6_gram233_run0 := by decide +kernel

private def box27686_6_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram233_run0.bind (run row27686Orientation.signs 23 0x632161902130321063b996b8b39898b686a561a5a693a98385732173904360727632967153719741983140317621))).map Grid.toRows)
private def box27686_6_gram233_run32 : Option (Grid 12) := box27686_6_gram233_run32Rows.map Grid.ofRows
private theorem box27686_6_gram233_run32_eq : (box27686_6_gram233_run0.bind (run row27686Orientation.signs 23 0x632161902130321063b996b8b39898b686a561a5a693a98385732173904360727632967153719741983140317621)) = box27686_6_gram233_run32 := by decide +kernel

private theorem box27686_6_gram233_run : box27686_6_gram231_right.bind (run row27686Orientation.signs 55 0x632161902130321063b996b8b39898b686a561a5a693a983857321739043607276329671537197419831403176216321a9402130321086b961a587a375a32173a0739853954391439043763287a175a196718571a4715471a371637153714371974197317031a621762121303210) = box27686_6_gram233_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x632161902130321063b996b8b39898b686a561a5a693a983857321739043607276329671537197419831403176216321a9402130321086b961a587a375a32173a0739853954391439043763287a175a196718571a4715471a371637153714371974197317031a621762121303210 box27686_6_gram233_run0_eq (box27686_6_gram233_run32_eq)

def box27686_6_gram233 : Tree 12 := .close 55 0x632161902130321063b996b8b39898b686a561a5a693a983857321739043607276329671537197419831403176216321a9402130321086b961a587a375a32173a0739853954391439043763287a175a196718571a4715471a371637153714371974197317031a621762121303210
private theorem box27686_6_gram233_checked : box27686_6_gram233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram231_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram233_run (by decide +kernel)

def box27686_6_gram231 : Tree 12 := .split 37 0x61a5a27376a2a6212130321061a5a2732173a6212130321061a52173a62121303210a27321303210217321303210217370322130321063525273217361522130321087a375a32173a371 1 7 (-75657216299185) box27686_6_gram232 box27686_6_gram233
private theorem box27686_6_gram231_checked : box27686_6_gram231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram229_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram231_run box27686_6_gram231_left_eq box27686_6_gram231_right_eq box27686_6_gram232_checked box27686_6_gram233_checked

def box27686_6_gram229 : Tree 12 := .split 6 0x632060525041527375a13210 3 7 (-24372421880738) box27686_6_gram230 box27686_6_gram231
private theorem box27686_6_gram229_checked : box27686_6_gram229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram228_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram229_run box27686_6_gram229_left_eq box27686_6_gram229_right_eq box27686_6_gram230_checked box27686_6_gram231_checked

private def box27686_6_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram228_right.bind (run row27686Orientation.signs 32 0x321061a52173a6212130321061a5a2732173213032102173213032102173a653635250312130632032105273217360525371213032105273217387a175a1a471a37121303210))).map Grid.toRows)
private def box27686_6_gram234_run0 : Option (Grid 12) := box27686_6_gram234_run0Rows.map Grid.ofRows
private theorem box27686_6_gram234_run0_eq : (box27686_6_gram228_right.bind (run row27686Orientation.signs 32 0x321061a52173a6212130321061a5a2732173213032102173213032102173a653635250312130632032105273217360525371213032105273217387a175a1a471a37121303210)) = box27686_6_gram234_run0 := by decide +kernel

private def box27686_6_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram234_run0.bind (run row27686Orientation.signs 3 0x321061a52173))).map Grid.toRows)
private def box27686_6_gram234_run32 : Option (Grid 12) := box27686_6_gram234_run32Rows.map Grid.ofRows
private theorem box27686_6_gram234_run32_eq : (box27686_6_gram234_run0.bind (run row27686Orientation.signs 3 0x321061a52173)) = box27686_6_gram234_run32 := by decide +kernel

private theorem box27686_6_gram234_run : box27686_6_gram228_right.bind (run row27686Orientation.signs 35 0x321061a52173a6212130321061a5a2732173213032102173213032102173a653635250312130632032105273217360525371213032105273217387a175a1a471a37121303210) = box27686_6_gram234_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x321061a52173a6212130321061a5a2732173213032102173213032102173a653635250312130632032105273217360525371213032105273217387a175a1a471a37121303210 box27686_6_gram234_run0_eq (box27686_6_gram234_run32_eq)

private def box27686_6_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram234_run32 0 0 3 7 (-24372421880738) false).map Grid.toRows)
private def box27686_6_gram234_left : Option (Grid 12) := box27686_6_gram234_leftRows.map Grid.ofRows
private theorem box27686_6_gram234_left_eq : splitChild? row27686Orientation.signs box27686_6_gram234_run32 0 0 3 7 (-24372421880738) false = box27686_6_gram234_left := by decide +kernel

private def box27686_6_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram234_run32 0 0 3 7 (-24372421880738) true).map Grid.toRows)
private def box27686_6_gram234_right : Option (Grid 12) := box27686_6_gram234_rightRows.map Grid.ofRows
private theorem box27686_6_gram234_right_eq : splitChild? row27686Orientation.signs box27686_6_gram234_run32 0 0 3 7 (-24372421880738) true = box27686_6_gram234_right := by decide +kernel

private def box27686_6_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram234_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_6_gram235_run0 : Option (Grid 12) := box27686_6_gram235_run0Rows.map Grid.ofRows
private theorem box27686_6_gram235_run0_eq : (box27686_6_gram234_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_6_gram235_run0 := by decide +kernel

private theorem box27686_6_gram235_run : box27686_6_gram234_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_6_gram235_run0 :=
  box27686_6_gram235_run0_eq

def box27686_6_gram235 : Tree 12 := .close 1 0x3174
private theorem box27686_6_gram235_checked : box27686_6_gram235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram234_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram235_run (by decide +kernel)

private def box27686_6_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram234_right.bind (run row27686Orientation.signs 32 0x9061603160216190916063b996b8b39898b661a590a3a693a983a382607276328261862163216021984021309610321086b963b9b39898b661a5a693a983a273827321738432809182614231862163216021a940984021309610321086b998b661a5827321738073637260728432703280918261a0514231a621862176216021984021309610321098b661a5a273827321738073507376a28432703282614231a6218621602121309610321061a5a273827321736052a6212130321087a375a3a27352732173a0735073a3717031))).map Grid.toRows)
private def box27686_6_gram236_run0 : Option (Grid 12) := box27686_6_gram236_run0Rows.map Grid.ofRows
private theorem box27686_6_gram236_run0_eq : (box27686_6_gram234_right.bind (run row27686Orientation.signs 32 0x9061603160216190916063b996b8b39898b661a590a3a693a983a382607276328261862163216021984021309610321086b963b9b39898b661a5a693a983a273827321738432809182614231862163216021a940984021309610321086b998b661a5827321738073637260728432703280918261a0514231a621862176216021984021309610321098b661a5a273827321738073507376a28432703282614231a6218621602121309610321061a5a273827321736052a6212130321087a375a3a27352732173a0735073a3717031)) = box27686_6_gram236_run0 := by decide +kernel

private def box27686_6_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram236_run0.bind (run row27686Orientation.signs 32 0x9061603160216190916063b996b8b39898b661a590a3a693a983a382607276328261862163216021984021309610321086b963b9b39898b661a5a693a983a273827321738432809182614231862163216021a940984021309610321086b998b661a5827321738073637260728432703280918261a0514231a621862176216021984021309610321098b661a5a273))).map Grid.toRows)
private def box27686_6_gram236_run32 : Option (Grid 12) := box27686_6_gram236_run32Rows.map Grid.ofRows
private theorem box27686_6_gram236_run32_eq : (box27686_6_gram236_run0.bind (run row27686Orientation.signs 32 0x9061603160216190916063b996b8b39898b661a590a3a693a983a382607276328261862163216021984021309610321086b963b9b39898b661a5a693a983a273827321738432809182614231862163216021a940984021309610321086b998b661a5827321738073637260728432703280918261a0514231a621862176216021984021309610321098b661a5a273)) = box27686_6_gram236_run32 := by decide +kernel

private def box27686_6_gram236_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram236_run32.bind (run row27686Orientation.signs 32 0x9061603160216190916063b996b8b39898b661a590a3a693a983a382607276328261862163216021984021309610321086b963b9b39898b661a5a693a983a2738273217384328091826142318621))).map Grid.toRows)
private def box27686_6_gram236_run64 : Option (Grid 12) := box27686_6_gram236_run64Rows.map Grid.ofRows
private theorem box27686_6_gram236_run64_eq : (box27686_6_gram236_run32.bind (run row27686Orientation.signs 32 0x9061603160216190916063b996b8b39898b661a590a3a693a983a382607276328261862163216021984021309610321086b963b9b39898b661a5a693a983a2738273217384328091826142318621)) = box27686_6_gram236_run64 := by decide +kernel

private def box27686_6_gram236_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram236_run64.bind (run row27686Orientation.signs 7 0x9061603160216190916063b996b8))).map Grid.toRows)
private def box27686_6_gram236_run96 : Option (Grid 12) := box27686_6_gram236_run96Rows.map Grid.ofRows
private theorem box27686_6_gram236_run96_eq : (box27686_6_gram236_run64.bind (run row27686Orientation.signs 7 0x9061603160216190916063b996b8)) = box27686_6_gram236_run96 := by decide +kernel

private theorem box27686_6_gram236_run : box27686_6_gram234_right.bind (run row27686Orientation.signs 103 0x9061603160216190916063b996b8b39898b661a590a3a693a983a382607276328261862163216021984021309610321086b963b9b39898b661a5a693a983a273827321738432809182614231862163216021a940984021309610321086b998b661a5827321738073637260728432703280918261a0514231a621862176216021984021309610321098b661a5a273827321738073507376a28432703282614231a6218621602121309610321061a5a273827321736052a6212130321087a375a3a27352732173a0735073a3717031) = box27686_6_gram236_run96 :=
  run_from_eq row27686Orientation.signs 32 71 0x9061603160216190916063b996b8b39898b661a590a3a693a983a382607276328261862163216021984021309610321086b963b9b39898b661a5a693a983a273827321738432809182614231862163216021a940984021309610321086b998b661a5827321738073637260728432703280918261a0514231a621862176216021984021309610321098b661a5a273827321738073507376a28432703282614231a6218621602121309610321061a5a273827321736052a6212130321087a375a3a27352732173a0735073a3717031 box27686_6_gram236_run0_eq (run_from_eq row27686Orientation.signs 32 39 0x9061603160216190916063b996b8b39898b661a590a3a693a983a382607276328261862163216021984021309610321086b963b9b39898b661a5a693a983a273827321738432809182614231862163216021a940984021309610321086b998b661a5827321738073637260728432703280918261a0514231a621862176216021984021309610321098b661a5a273 box27686_6_gram236_run32_eq (run_from_eq row27686Orientation.signs 32 7 0x9061603160216190916063b996b8b39898b661a590a3a693a983a382607276328261862163216021984021309610321086b963b9b39898b661a5a693a983a2738273217384328091826142318621 box27686_6_gram236_run64_eq (box27686_6_gram236_run96_eq)))

def box27686_6_gram236 : Tree 12 := .close 103 0x9061603160216190916063b996b8b39898b661a590a3a693a983a382607276328261862163216021984021309610321086b963b9b39898b661a5a693a983a273827321738432809182614231862163216021a940984021309610321086b998b661a5827321738073637260728432703280918261a0514231a621862176216021984021309610321098b661a5a273827321738073507376a28432703282614231a6218621602121309610321061a5a273827321736052a6212130321087a375a3a27352732173a0735073a3717031
private theorem box27686_6_gram236_checked : box27686_6_gram236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram234_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram236_run (by decide +kernel)

def box27686_6_gram234 : Tree 12 := .split 35 0x321061a52173a6212130321061a5a2732173213032102173213032102173a653635250312130632032105273217360525371213032105273217387a175a1a471a37121303210 3 7 (-24372421880738) box27686_6_gram235 box27686_6_gram236
private theorem box27686_6_gram234_checked : box27686_6_gram234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram228_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram234_run box27686_6_gram234_left_eq box27686_6_gram234_right_eq box27686_6_gram235_checked box27686_6_gram236_checked

def box27686_6_gram228 : Tree 12 := .split 21 0x217321303210849321738091983150319140213032102173a94195414031213032102173914353714371 1 10 (134486167441727) box27686_6_gram229 box27686_6_gram234
private theorem box27686_6_gram228_checked : box27686_6_gram228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram220_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram228_run box27686_6_gram228_left_eq box27686_6_gram228_right_eq box27686_6_gram229_checked box27686_6_gram234_checked

def box27686_6_gram220 : Tree 12 := .split 4 0x3270437575a37031 1 7 (-87423006527693) box27686_6_gram221 box27686_6_gram228
theorem box27686_6_gram220_checked : box27686_6_gram220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram219_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram220_run box27686_6_gram220_left_eq box27686_6_gram220_right_eq box27686_6_gram221_checked box27686_6_gram228_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
