module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_2_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram184_right.bind (run row27686Orientation.signs 5 0x437575a154a1a471a351))).map Grid.toRows)
private def box27686_2_gram224_run0 : Option (Grid 12) := box27686_2_gram224_run0Rows.map Grid.ofRows
private theorem box27686_2_gram224_run0_eq : (box27686_2_gram184_right.bind (run row27686Orientation.signs 5 0x437575a154a1a471a351)) = box27686_2_gram224_run0 := by decide +kernel

private theorem box27686_2_gram224_run : box27686_2_gram184_right.bind (run row27686Orientation.signs 5 0x437575a154a1a471a351) = box27686_2_gram224_run0 :=
  box27686_2_gram224_run0_eq

private def box27686_2_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram224_run0 0 0 3 7 (-14002409233223) false).map Grid.toRows)
private def box27686_2_gram224_left : Option (Grid 12) := box27686_2_gram224_leftRows.map Grid.ofRows
private theorem box27686_2_gram224_left_eq : splitChild? row27686Orientation.signs box27686_2_gram224_run0 0 0 3 7 (-14002409233223) false = box27686_2_gram224_left := by decide +kernel

private def box27686_2_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram224_run0 0 0 3 7 (-14002409233223) true).map Grid.toRows)
private def box27686_2_gram224_right : Option (Grid 12) := box27686_2_gram224_rightRows.map Grid.ofRows
private theorem box27686_2_gram224_right_eq : splitChild? row27686Orientation.signs box27686_2_gram224_run0 0 0 3 7 (-14002409233223) true = box27686_2_gram224_right := by decide +kernel

private def box27686_2_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram224_left.bind (run row27686Orientation.signs 17 0x2130a03140313270a173914370324371703132709230437575a371a37032a3717031))).map Grid.toRows)
private def box27686_2_gram225_run0 : Option (Grid 12) := box27686_2_gram225_run0Rows.map Grid.ofRows
private theorem box27686_2_gram225_run0_eq : (box27686_2_gram224_left.bind (run row27686Orientation.signs 17 0x2130a03140313270a173914370324371703132709230437575a371a37032a3717031)) = box27686_2_gram225_run0 := by decide +kernel

private theorem box27686_2_gram225_run : box27686_2_gram224_left.bind (run row27686Orientation.signs 17 0x2130a03140313270a173914370324371703132709230437575a371a37032a3717031) = box27686_2_gram225_run0 :=
  box27686_2_gram225_run0_eq

private def box27686_2_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram225_run0 0 0 1 7 (-87906624819253) false).map Grid.toRows)
private def box27686_2_gram225_left : Option (Grid 12) := box27686_2_gram225_leftRows.map Grid.ofRows
private theorem box27686_2_gram225_left_eq : splitChild? row27686Orientation.signs box27686_2_gram225_run0 0 0 1 7 (-87906624819253) false = box27686_2_gram225_left := by decide +kernel

private def box27686_2_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram225_run0 0 0 1 7 (-87906624819253) true).map Grid.toRows)
private def box27686_2_gram225_right : Option (Grid 12) := box27686_2_gram225_rightRows.map Grid.ofRows
private theorem box27686_2_gram225_right_eq : splitChild? row27686Orientation.signs box27686_2_gram225_run0 0 0 1 7 (-87906624819253) true = box27686_2_gram225_right := by decide +kernel

private def box27686_2_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram225_left.bind (run row27686Orientation.signs 30 0xb79497319140b78390838091b39880a3879398739173a0515041973197409871547170314031974087a375a3a1739143a37153714371974173417031))).map Grid.toRows)
private def box27686_2_gram226_run0 : Option (Grid 12) := box27686_2_gram226_run0Rows.map Grid.ofRows
private theorem box27686_2_gram226_run0_eq : (box27686_2_gram225_left.bind (run row27686Orientation.signs 30 0xb79497319140b78390838091b39880a3879398739173a0515041973197409871547170314031974087a375a3a1739143a37153714371974173417031)) = box27686_2_gram226_run0 := by decide +kernel

private theorem box27686_2_gram226_run : box27686_2_gram225_left.bind (run row27686Orientation.signs 30 0xb79497319140b78390838091b39880a3879398739173a0515041973197409871547170314031974087a375a3a1739143a37153714371974173417031) = box27686_2_gram226_run0 :=
  box27686_2_gram226_run0_eq

private def box27686_2_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram226_run0 0 0 1 10 (173706474629698) false).map Grid.toRows)
private def box27686_2_gram226_left : Option (Grid 12) := box27686_2_gram226_leftRows.map Grid.ofRows
private theorem box27686_2_gram226_left_eq : splitChild? row27686Orientation.signs box27686_2_gram226_run0 0 0 1 10 (173706474629698) false = box27686_2_gram226_left := by decide +kernel

private def box27686_2_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram226_run0 0 0 1 10 (173706474629698) true).map Grid.toRows)
private def box27686_2_gram226_right : Option (Grid 12) := box27686_2_gram226_rightRows.map Grid.ofRows
private theorem box27686_2_gram226_right_eq : splitChild? row27686Orientation.signs box27686_2_gram226_run0 0 0 1 10 (173706474629698) true = box27686_2_gram226_right := by decide +kernel

private theorem box27686_2_gram227_run : box27686_2_gram226_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram226_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram226_left

private def box27686_2_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram226_left 0 0 1 7 (-98709005216765) false).map Grid.toRows)
private def box27686_2_gram227_left : Option (Grid 12) := box27686_2_gram227_leftRows.map Grid.ofRows
private theorem box27686_2_gram227_left_eq : splitChild? row27686Orientation.signs box27686_2_gram226_left 0 0 1 7 (-98709005216765) false = box27686_2_gram227_left := by decide +kernel

private def box27686_2_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram226_left 0 0 1 7 (-98709005216765) true).map Grid.toRows)
private def box27686_2_gram227_right : Option (Grid 12) := box27686_2_gram227_rightRows.map Grid.ofRows
private theorem box27686_2_gram227_right_eq : splitChild? row27686Orientation.signs box27686_2_gram226_left 0 0 1 7 (-98709005216765) true = box27686_2_gram227_right := by decide +kernel

private def box27686_2_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram227_left.bind (run row27686Orientation.signs 12 0x52b6b2a3b573a27352733270b398b7949783987373417031))).map Grid.toRows)
private def box27686_2_gram228_run0 : Option (Grid 12) := box27686_2_gram228_run0Rows.map Grid.ofRows
private theorem box27686_2_gram228_run0_eq : (box27686_2_gram227_left.bind (run row27686Orientation.signs 12 0x52b6b2a3b573a27352733270b398b7949783987373417031)) = box27686_2_gram228_run0 := by decide +kernel

private theorem box27686_2_gram228_run : box27686_2_gram227_left.bind (run row27686Orientation.signs 12 0x52b6b2a3b573a27352733270b398b7949783987373417031) = box27686_2_gram228_run0 :=
  box27686_2_gram228_run0_eq

def box27686_2_gram228 : Tree 12 := .close 12 0x52b6b2a3b573a27352733270b398b7949783987373417031
private theorem box27686_2_gram228_checked : box27686_2_gram228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram227_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram228_run (by decide +kernel)

private def box27686_2_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram227_right.bind (run row27686Orientation.signs 10 0x52b6b2a3b573a27352733270b398987373417031))).map Grid.toRows)
private def box27686_2_gram229_run0 : Option (Grid 12) := box27686_2_gram229_run0Rows.map Grid.ofRows
private theorem box27686_2_gram229_run0_eq : (box27686_2_gram227_right.bind (run row27686Orientation.signs 10 0x52b6b2a3b573a27352733270b398987373417031)) = box27686_2_gram229_run0 := by decide +kernel

private theorem box27686_2_gram229_run : box27686_2_gram227_right.bind (run row27686Orientation.signs 10 0x52b6b2a3b573a27352733270b398987373417031) = box27686_2_gram229_run0 :=
  box27686_2_gram229_run0_eq

def box27686_2_gram229 : Tree 12 := .close 10 0x52b6b2a3b573a27352733270b398987373417031
private theorem box27686_2_gram229_checked : box27686_2_gram229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram227_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram229_run (by decide +kernel)

def box27686_2_gram227 : Tree 12 := .split 0 0x0 1 7 (-98709005216765) box27686_2_gram228 box27686_2_gram229
private theorem box27686_2_gram227_checked : box27686_2_gram227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram226_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram227_run box27686_2_gram227_left_eq box27686_2_gram227_right_eq box27686_2_gram228_checked box27686_2_gram229_checked

private def box27686_2_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram226_right.bind (run row27686Orientation.signs 32 0xb795b78585b4b58487a375a3b793b4938493b7839573857375a1857184715471a3715371437187417341974095b8b39881a7b375b79497a387a375a371a370a38493a983b7839873b5738573a17387a185a175a173a1a371a031))).map Grid.toRows)
private def box27686_2_gram230_run0 : Option (Grid 12) := box27686_2_gram230_run0Rows.map Grid.ofRows
private theorem box27686_2_gram230_run0_eq : (box27686_2_gram226_right.bind (run row27686Orientation.signs 32 0xb795b78585b4b58487a375a3b793b4938493b7839573857375a1857184715471a3715371437187417341974095b8b39881a7b375b79497a387a375a371a370a38493a983b7839873b5738573a17387a185a175a173a1a371a031)) = box27686_2_gram230_run0 := by decide +kernel

private def box27686_2_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram230_run0.bind (run row27686Orientation.signs 13 0xb795b78585b4b58487a375a3b793b4938493b7839573857375a1))).map Grid.toRows)
private def box27686_2_gram230_run32 : Option (Grid 12) := box27686_2_gram230_run32Rows.map Grid.ofRows
private theorem box27686_2_gram230_run32_eq : (box27686_2_gram230_run0.bind (run row27686Orientation.signs 13 0xb795b78585b4b58487a375a3b793b4938493b7839573857375a1)) = box27686_2_gram230_run32 := by decide +kernel

private theorem box27686_2_gram230_run : box27686_2_gram226_right.bind (run row27686Orientation.signs 45 0xb795b78585b4b58487a375a3b793b4938493b7839573857375a1857184715471a3715371437187417341974095b8b39881a7b375b79497a387a375a371a370a38493a983b7839873b5738573a17387a185a175a173a1a371a031) = box27686_2_gram230_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xb795b78585b4b58487a375a3b793b4938493b7839573857375a1857184715471a3715371437187417341974095b8b39881a7b375b79497a387a375a371a370a38493a983b7839873b5738573a17387a185a175a173a1a371a031 box27686_2_gram230_run0_eq (box27686_2_gram230_run32_eq)

def box27686_2_gram230 : Tree 12 := .close 45 0xb795b78585b4b58487a375a3b793b4938493b7839573857375a1857184715471a3715371437187417341974095b8b39881a7b375b79497a387a375a371a370a38493a983b7839873b5738573a17387a185a175a173a1a371a031
private theorem box27686_2_gram230_checked : box27686_2_gram230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram226_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram230_run (by decide +kernel)

def box27686_2_gram226 : Tree 12 := .split 30 0xb79497319140b78390838091b39880a3879398739173a0515041973197409871547170314031974087a375a3a1739143a37153714371974173417031 1 10 (173706474629698) box27686_2_gram227 box27686_2_gram230
private theorem box27686_2_gram226_checked : box27686_2_gram226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram225_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram226_run box27686_2_gram226_left_eq box27686_2_gram226_right_eq box27686_2_gram227_checked box27686_2_gram230_checked

private def box27686_2_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram225_right.bind (run row27686Orientation.signs 32 0x76a5a6957695a693a973967395737692956263527632973196216321a6909740914021309610321061a592a3a973a273527391732173a653635260527032a940974021306320321090a352732173a07360527032a4719741a931a03170315031403132a0914021303210a67575a352a350a3a983a2735273a1732173a0739143a3715371437173417031))).map Grid.toRows)
private def box27686_2_gram231_run0 : Option (Grid 12) := box27686_2_gram231_run0Rows.map Grid.ofRows
private theorem box27686_2_gram231_run0_eq : (box27686_2_gram225_right.bind (run row27686Orientation.signs 32 0x76a5a6957695a693a973967395737692956263527632973196216321a6909740914021309610321061a592a3a973a273527391732173a653635260527032a940974021306320321090a352732173a07360527032a4719741a931a03170315031403132a0914021303210a67575a352a350a3a983a2735273a1732173a0739143a3715371437173417031)) = box27686_2_gram231_run0 := by decide +kernel

private def box27686_2_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram231_run0.bind (run row27686Orientation.signs 32 0x76a5a6957695a693a973967395737692956263527632973196216321a6909740914021309610321061a592a3a973a273527391732173a653635260527032a940974021306320321090a3))).map Grid.toRows)
private def box27686_2_gram231_run32 : Option (Grid 12) := box27686_2_gram231_run32Rows.map Grid.ofRows
private theorem box27686_2_gram231_run32_eq : (box27686_2_gram231_run0.bind (run row27686Orientation.signs 32 0x76a5a6957695a693a973967395737692956263527632973196216321a6909740914021309610321061a592a3a973a273527391732173a653635260527032a940974021306320321090a3)) = box27686_2_gram231_run32 := by decide +kernel

private def box27686_2_gram231_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram231_run32.bind (run row27686Orientation.signs 5 0x76a5a6957695a693a973))).map Grid.toRows)
private def box27686_2_gram231_run64 : Option (Grid 12) := box27686_2_gram231_run64Rows.map Grid.ofRows
private theorem box27686_2_gram231_run64_eq : (box27686_2_gram231_run32.bind (run row27686Orientation.signs 5 0x76a5a6957695a693a973)) = box27686_2_gram231_run64 := by decide +kernel

private theorem box27686_2_gram231_run : box27686_2_gram225_right.bind (run row27686Orientation.signs 69 0x76a5a6957695a693a973967395737692956263527632973196216321a6909740914021309610321061a592a3a973a273527391732173a653635260527032a940974021306320321090a352732173a07360527032a4719741a931a03170315031403132a0914021303210a67575a352a350a3a983a2735273a1732173a0739143a3715371437173417031) = box27686_2_gram231_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x76a5a6957695a693a973967395737692956263527632973196216321a6909740914021309610321061a592a3a973a273527391732173a653635260527032a940974021306320321090a352732173a07360527032a4719741a931a03170315031403132a0914021303210a67575a352a350a3a983a2735273a1732173a0739143a3715371437173417031 box27686_2_gram231_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x76a5a6957695a693a973967395737692956263527632973196216321a6909740914021309610321061a592a3a973a273527391732173a653635260527032a940974021306320321090a3 box27686_2_gram231_run32_eq (box27686_2_gram231_run64_eq))

def box27686_2_gram231 : Tree 12 := .close 69 0x76a5a6957695a693a973967395737692956263527632973196216321a6909740914021309610321061a592a3a973a273527391732173a653635260527032a940974021306320321090a352732173a07360527032a4719741a931a03170315031403132a0914021303210a67575a352a350a3a983a2735273a1732173a0739143a3715371437173417031
private theorem box27686_2_gram231_checked : box27686_2_gram231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram225_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram231_run (by decide +kernel)

def box27686_2_gram225 : Tree 12 := .split 17 0x2130a03140313270a173914370324371703132709230437575a371a37032a3717031 1 7 (-87906624819253) box27686_2_gram226 box27686_2_gram231
private theorem box27686_2_gram225_checked : box27686_2_gram225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram224_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram225_run box27686_2_gram225_left_eq box27686_2_gram225_right_eq box27686_2_gram226_checked box27686_2_gram231_checked

private def box27686_2_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram224_right.bind (run row27686Orientation.signs 5 0x213095415471a93175a3))).map Grid.toRows)
private def box27686_2_gram232_run0 : Option (Grid 12) := box27686_2_gram232_run0Rows.map Grid.ofRows
private theorem box27686_2_gram232_run0_eq : (box27686_2_gram224_right.bind (run row27686Orientation.signs 5 0x213095415471a93175a3)) = box27686_2_gram232_run0 := by decide +kernel

private theorem box27686_2_gram232_run : box27686_2_gram224_right.bind (run row27686Orientation.signs 5 0x213095415471a93175a3) = box27686_2_gram232_run0 :=
  box27686_2_gram232_run0_eq

private def box27686_2_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram232_run0 0 0 1 7 (-85803722768117) false).map Grid.toRows)
private def box27686_2_gram232_left : Option (Grid 12) := box27686_2_gram232_leftRows.map Grid.ofRows
private theorem box27686_2_gram232_left_eq : splitChild? row27686Orientation.signs box27686_2_gram232_run0 0 0 1 7 (-85803722768117) false = box27686_2_gram232_left := by decide +kernel

private def box27686_2_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram232_run0 0 0 1 7 (-85803722768117) true).map Grid.toRows)
private def box27686_2_gram232_right : Option (Grid 12) := box27686_2_gram232_rightRows.map Grid.ofRows
private theorem box27686_2_gram232_right_eq : splitChild? row27686Orientation.signs box27686_2_gram232_run0 0 0 1 7 (-85803722768117) true = box27686_2_gram232_right := by decide +kernel

private def box27686_2_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram232_left.bind (run row27686Orientation.signs 4 0x9831403191434371))).map Grid.toRows)
private def box27686_2_gram233_run0 : Option (Grid 12) := box27686_2_gram233_run0Rows.map Grid.ofRows
private theorem box27686_2_gram233_run0_eq : (box27686_2_gram232_left.bind (run row27686Orientation.signs 4 0x9831403191434371)) = box27686_2_gram233_run0 := by decide +kernel

private theorem box27686_2_gram233_run : box27686_2_gram232_left.bind (run row27686Orientation.signs 4 0x9831403191434371) = box27686_2_gram233_run0 :=
  box27686_2_gram233_run0_eq

private def box27686_2_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram233_run0 0 0 1 10 (177939835893379) false).map Grid.toRows)
private def box27686_2_gram233_left : Option (Grid 12) := box27686_2_gram233_leftRows.map Grid.ofRows
private theorem box27686_2_gram233_left_eq : splitChild? row27686Orientation.signs box27686_2_gram233_run0 0 0 1 10 (177939835893379) false = box27686_2_gram233_left := by decide +kernel

private def box27686_2_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram233_run0 0 0 1 10 (177939835893379) true).map Grid.toRows)
private def box27686_2_gram233_right : Option (Grid 12) := box27686_2_gram233_rightRows.map Grid.ofRows
private theorem box27686_2_gram233_right_eq : splitChild? row27686Orientation.signs box27686_2_gram233_run0 0 0 1 10 (177939835893379) true = box27686_2_gram233_right := by decide +kernel

private def box27686_2_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram233_left.bind (run row27686Orientation.signs 3 0x87a1a471a341))).map Grid.toRows)
private def box27686_2_gram234_run0 : Option (Grid 12) := box27686_2_gram234_run0Rows.map Grid.ofRows
private theorem box27686_2_gram234_run0_eq : (box27686_2_gram233_left.bind (run row27686Orientation.signs 3 0x87a1a471a341)) = box27686_2_gram234_run0 := by decide +kernel

private theorem box27686_2_gram234_run : box27686_2_gram233_left.bind (run row27686Orientation.signs 3 0x87a1a471a341) = box27686_2_gram234_run0 :=
  box27686_2_gram234_run0_eq

private def box27686_2_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram234_run0 0 0 3 7 (-1872162220327) false).map Grid.toRows)
private def box27686_2_gram234_left : Option (Grid 12) := box27686_2_gram234_leftRows.map Grid.ofRows
private theorem box27686_2_gram234_left_eq : splitChild? row27686Orientation.signs box27686_2_gram234_run0 0 0 3 7 (-1872162220327) false = box27686_2_gram234_left := by decide +kernel

private def box27686_2_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram234_run0 0 0 3 7 (-1872162220327) true).map Grid.toRows)
private def box27686_2_gram234_right : Option (Grid 12) := box27686_2_gram234_rightRows.map Grid.ofRows
private theorem box27686_2_gram234_right_eq : splitChild? row27686Orientation.signs box27686_2_gram234_run0 0 0 3 7 (-1872162220327) true = box27686_2_gram234_right := by decide +kernel

private def box27686_2_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram234_left.bind (run row27686Orientation.signs 12 0x984080a38493809184719741a341a041403184a787a34371))).map Grid.toRows)
private def box27686_2_gram235_run0 : Option (Grid 12) := box27686_2_gram235_run0Rows.map Grid.ofRows
private theorem box27686_2_gram235_run0_eq : (box27686_2_gram234_left.bind (run row27686Orientation.signs 12 0x984080a38493809184719741a341a041403184a787a34371)) = box27686_2_gram235_run0 := by decide +kernel

private theorem box27686_2_gram235_run : box27686_2_gram234_left.bind (run row27686Orientation.signs 12 0x984080a38493809184719741a341a041403184a787a34371) = box27686_2_gram235_run0 :=
  box27686_2_gram235_run0_eq

private def box27686_2_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram235_run0 0 0 1 7 (-97657554191197) false).map Grid.toRows)
private def box27686_2_gram235_left : Option (Grid 12) := box27686_2_gram235_leftRows.map Grid.ofRows
private theorem box27686_2_gram235_left_eq : splitChild? row27686Orientation.signs box27686_2_gram235_run0 0 0 1 7 (-97657554191197) false = box27686_2_gram235_left := by decide +kernel

private def box27686_2_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram235_run0 0 0 1 7 (-97657554191197) true).map Grid.toRows)
private def box27686_2_gram235_right : Option (Grid 12) := box27686_2_gram235_rightRows.map Grid.ofRows
private theorem box27686_2_gram235_right_eq : splitChild? row27686Orientation.signs box27686_2_gram235_run0 0 0 1 7 (-97657554191197) true = box27686_2_gram235_right := by decide +kernel

private def box27686_2_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram235_left.bind (run row27686Orientation.signs 17 0x52b6b2a3b5735273b398b79475a3b78397839873a27387413270974087a384937031))).map Grid.toRows)
private def box27686_2_gram236_run0 : Option (Grid 12) := box27686_2_gram236_run0Rows.map Grid.ofRows
private theorem box27686_2_gram236_run0_eq : (box27686_2_gram235_left.bind (run row27686Orientation.signs 17 0x52b6b2a3b5735273b398b79475a3b78397839873a27387413270974087a384937031)) = box27686_2_gram236_run0 := by decide +kernel

private theorem box27686_2_gram236_run : box27686_2_gram235_left.bind (run row27686Orientation.signs 17 0x52b6b2a3b5735273b398b79475a3b78397839873a27387413270974087a384937031) = box27686_2_gram236_run0 :=
  box27686_2_gram236_run0_eq

def box27686_2_gram236 : Tree 12 := .close 17 0x52b6b2a3b5735273b398b79475a3b78397839873a27387413270974087a384937031
private theorem box27686_2_gram236_checked : box27686_2_gram236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram235_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram236_run (by decide +kernel)

private def box27686_2_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram235_right.bind (run row27686Orientation.signs 20 0x52b6b2a3b573b398b794b78397839873a273527387413270974087a375a38493a371537143717031))).map Grid.toRows)
private def box27686_2_gram237_run0 : Option (Grid 12) := box27686_2_gram237_run0Rows.map Grid.ofRows
private theorem box27686_2_gram237_run0_eq : (box27686_2_gram235_right.bind (run row27686Orientation.signs 20 0x52b6b2a3b573b398b794b78397839873a273527387413270974087a375a38493a371537143717031)) = box27686_2_gram237_run0 := by decide +kernel

private theorem box27686_2_gram237_run : box27686_2_gram235_right.bind (run row27686Orientation.signs 20 0x52b6b2a3b573b398b794b78397839873a273527387413270974087a375a38493a371537143717031) = box27686_2_gram237_run0 :=
  box27686_2_gram237_run0_eq

def box27686_2_gram237 : Tree 12 := .close 20 0x52b6b2a3b573b398b794b78397839873a273527387413270974087a375a38493a371537143717031
private theorem box27686_2_gram237_checked : box27686_2_gram237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram235_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram237_run (by decide +kernel)

def box27686_2_gram235 : Tree 12 := .split 12 0x984080a38493809184719741a341a041403184a787a34371 1 7 (-97657554191197) box27686_2_gram236 box27686_2_gram237
private theorem box27686_2_gram235_checked : box27686_2_gram235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram234_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram235_run box27686_2_gram235_left_eq box27686_2_gram235_right_eq box27686_2_gram236_checked box27686_2_gram237_checked

private def box27686_2_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram234_right.bind (run row27686Orientation.signs 3 0x84a787a375a3))).map Grid.toRows)
private def box27686_2_gram238_run0 : Option (Grid 12) := box27686_2_gram238_run0Rows.map Grid.ofRows
private theorem box27686_2_gram238_run0_eq : (box27686_2_gram234_right.bind (run row27686Orientation.signs 3 0x84a787a375a3)) = box27686_2_gram238_run0 := by decide +kernel

private theorem box27686_2_gram238_run : box27686_2_gram234_right.bind (run row27686Orientation.signs 3 0x84a787a375a3) = box27686_2_gram238_run0 :=
  box27686_2_gram238_run0_eq

private def box27686_2_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram238_run0 0 0 1 7 (-97657554191197) false).map Grid.toRows)
private def box27686_2_gram238_left : Option (Grid 12) := box27686_2_gram238_leftRows.map Grid.ofRows
private theorem box27686_2_gram238_left_eq : splitChild? row27686Orientation.signs box27686_2_gram238_run0 0 0 1 7 (-97657554191197) false = box27686_2_gram238_left := by decide +kernel

private def box27686_2_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram238_run0 0 0 1 7 (-97657554191197) true).map Grid.toRows)
private def box27686_2_gram238_right : Option (Grid 12) := box27686_2_gram238_rightRows.map Grid.ofRows
private theorem box27686_2_gram238_right_eq : splitChild? row27686Orientation.signs box27686_2_gram238_run0 0 0 1 7 (-97657554191197) true = box27686_2_gram238_right := by decide +kernel

private def box27686_2_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram238_left.bind (run row27686Orientation.signs 26 0xa15252b6b2a3b573b781b398b7948793b19397839873a27352739173217332709840974087a375a3849380738471a37197417031))).map Grid.toRows)
private def box27686_2_gram239_run0 : Option (Grid 12) := box27686_2_gram239_run0Rows.map Grid.ofRows
private theorem box27686_2_gram239_run0_eq : (box27686_2_gram238_left.bind (run row27686Orientation.signs 26 0xa15252b6b2a3b573b781b398b7948793b19397839873a27352739173217332709840974087a375a3849380738471a37197417031)) = box27686_2_gram239_run0 := by decide +kernel

private theorem box27686_2_gram239_run : box27686_2_gram238_left.bind (run row27686Orientation.signs 26 0xa15252b6b2a3b573b781b398b7948793b19397839873a27352739173217332709840974087a375a3849380738471a37197417031) = box27686_2_gram239_run0 :=
  box27686_2_gram239_run0_eq

def box27686_2_gram239 : Tree 12 := .close 26 0xa15252b6b2a3b573b781b398b7948793b19397839873a27352739173217332709840974087a375a3849380738471a37197417031
private theorem box27686_2_gram239_checked : box27686_2_gram239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram238_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram239_run (by decide +kernel)

private def box27686_2_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram238_right.bind (run row27686Orientation.signs 32 0x63a9a9b896b863b8b39898b696a5a6756372ba3276919671a621862186b996b8b39895b661a5b2659873b57391738173217376a2a621862196a032a0a9409740b39861a590a38793b78398739573a273827381732173a65363526052a051503132a0a94097409140b398b794879397839873a273527363725371a0514031327098409740a67587a375a38493a983a0738073507375a1a4718471a3715371437197417031))).map Grid.toRows)
private def box27686_2_gram240_run0 : Option (Grid 12) := box27686_2_gram240_run0Rows.map Grid.ofRows
private theorem box27686_2_gram240_run0_eq : (box27686_2_gram238_right.bind (run row27686Orientation.signs 32 0x63a9a9b896b863b8b39898b696a5a6756372ba3276919671a621862186b996b8b39895b661a5b2659873b57391738173217376a2a621862196a032a0a9409740b39861a590a38793b78398739573a273827381732173a65363526052a051503132a0a94097409140b398b794879397839873a273527363725371a0514031327098409740a67587a375a38493a983a0738073507375a1a4718471a3715371437197417031)) = box27686_2_gram240_run0 := by decide +kernel

private def box27686_2_gram240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram240_run0.bind (run row27686Orientation.signs 32 0x63a9a9b896b863b8b39898b696a5a6756372ba3276919671a621862186b996b8b39895b661a5b2659873b57391738173217376a2a621862196a032a0a9409740b39861a590a38793b78398739573a273827381732173a65363526052a051503132a0a940))).map Grid.toRows)
private def box27686_2_gram240_run32 : Option (Grid 12) := box27686_2_gram240_run32Rows.map Grid.ofRows
private theorem box27686_2_gram240_run32_eq : (box27686_2_gram240_run0.bind (run row27686Orientation.signs 32 0x63a9a9b896b863b8b39898b696a5a6756372ba3276919671a621862186b996b8b39895b661a5b2659873b57391738173217376a2a621862196a032a0a9409740b39861a590a38793b78398739573a273827381732173a65363526052a051503132a0a940)) = box27686_2_gram240_run32 := by decide +kernel

private def box27686_2_gram240_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram240_run32.bind (run row27686Orientation.signs 18 0x63a9a9b896b863b8b39898b696a5a6756372ba3276919671a621862186b996b8b39895b6))).map Grid.toRows)
private def box27686_2_gram240_run64 : Option (Grid 12) := box27686_2_gram240_run64Rows.map Grid.ofRows
private theorem box27686_2_gram240_run64_eq : (box27686_2_gram240_run32.bind (run row27686Orientation.signs 18 0x63a9a9b896b863b8b39898b696a5a6756372ba3276919671a621862186b996b8b39895b6)) = box27686_2_gram240_run64 := by decide +kernel

private theorem box27686_2_gram240_run : box27686_2_gram238_right.bind (run row27686Orientation.signs 82 0x63a9a9b896b863b8b39898b696a5a6756372ba3276919671a621862186b996b8b39895b661a5b2659873b57391738173217376a2a621862196a032a0a9409740b39861a590a38793b78398739573a273827381732173a65363526052a051503132a0a94097409140b398b794879397839873a273527363725371a0514031327098409740a67587a375a38493a983a0738073507375a1a4718471a3715371437197417031) = box27686_2_gram240_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x63a9a9b896b863b8b39898b696a5a6756372ba3276919671a621862186b996b8b39895b661a5b2659873b57391738173217376a2a621862196a032a0a9409740b39861a590a38793b78398739573a273827381732173a65363526052a051503132a0a94097409140b398b794879397839873a273527363725371a0514031327098409740a67587a375a38493a983a0738073507375a1a4718471a3715371437197417031 box27686_2_gram240_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x63a9a9b896b863b8b39898b696a5a6756372ba3276919671a621862186b996b8b39895b661a5b2659873b57391738173217376a2a621862196a032a0a9409740b39861a590a38793b78398739573a273827381732173a65363526052a051503132a0a940 box27686_2_gram240_run32_eq (box27686_2_gram240_run64_eq))

def box27686_2_gram240 : Tree 12 := .close 82 0x63a9a9b896b863b8b39898b696a5a6756372ba3276919671a621862186b996b8b39895b661a5b2659873b57391738173217376a2a621862196a032a0a9409740b39861a590a38793b78398739573a273827381732173a65363526052a051503132a0a94097409140b398b794879397839873a273527363725371a0514031327098409740a67587a375a38493a983a0738073507375a1a4718471a3715371437197417031
private theorem box27686_2_gram240_checked : box27686_2_gram240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram238_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram240_run (by decide +kernel)

def box27686_2_gram238 : Tree 12 := .split 3 0x84a787a375a3 1 7 (-97657554191197) box27686_2_gram239 box27686_2_gram240
private theorem box27686_2_gram238_checked : box27686_2_gram238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram234_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram238_run box27686_2_gram238_left_eq box27686_2_gram238_right_eq box27686_2_gram239_checked box27686_2_gram240_checked

def box27686_2_gram234 : Tree 12 := .split 3 0x87a1a471a341 3 7 (-1872162220327) box27686_2_gram235 box27686_2_gram238
private theorem box27686_2_gram234_checked : box27686_2_gram234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram233_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram234_run box27686_2_gram234_left_eq box27686_2_gram234_right_eq box27686_2_gram235_checked box27686_2_gram238_checked

private def box27686_2_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram233_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273527373a1a341b39832709840b375b79497a375a390a380a38493a983b783a173a073807387a1a4718471a3714371a0317031984084a787a381a371a380a387a173a1a471a371a931a431a031))).map Grid.toRows)
private def box27686_2_gram241_run0 : Option (Grid 12) := box27686_2_gram241_run0Rows.map Grid.ofRows
private theorem box27686_2_gram241_run0_eq : (box27686_2_gram233_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273527373a1a341b39832709840b375b79497a375a390a380a38493a983b783a173a073807387a1a4718471a3714371a0317031984084a787a381a371a380a387a173a1a471a371a931a431a031)) = box27686_2_gram241_run0 := by decide +kernel

private def box27686_2_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram241_run0.bind (run row27686Orientation.signs 10 0x52b6b2a3b573a273527373a1a341b39832709840))).map Grid.toRows)
private def box27686_2_gram241_run32 : Option (Grid 12) := box27686_2_gram241_run32Rows.map Grid.ofRows
private theorem box27686_2_gram241_run32_eq : (box27686_2_gram241_run0.bind (run row27686Orientation.signs 10 0x52b6b2a3b573a273527373a1a341b39832709840)) = box27686_2_gram241_run32 := by decide +kernel

private theorem box27686_2_gram241_run : box27686_2_gram233_right.bind (run row27686Orientation.signs 42 0x52b6b2a3b573a273527373a1a341b39832709840b375b79497a375a390a380a38493a983b783a173a073807387a1a4718471a3714371a0317031984084a787a381a371a380a387a173a1a471a371a931a431a031) = box27686_2_gram241_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x52b6b2a3b573a273527373a1a341b39832709840b375b79497a375a390a380a38493a983b783a173a073807387a1a4718471a3714371a0317031984084a787a381a371a380a387a173a1a471a371a931a431a031 box27686_2_gram241_run0_eq (box27686_2_gram241_run32_eq)

def box27686_2_gram241 : Tree 12 := .close 42 0x52b6b2a3b573a273527373a1a341b39832709840b375b79497a375a390a380a38493a983b783a173a073807387a1a4718471a3714371a0317031984084a787a381a371a380a387a173a1a471a371a931a431a031
private theorem box27686_2_gram241_checked : box27686_2_gram241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram233_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram241_run (by decide +kernel)

def box27686_2_gram233 : Tree 12 := .split 4 0x9831403191434371 1 10 (177939835893379) box27686_2_gram234 box27686_2_gram241
private theorem box27686_2_gram233_checked : box27686_2_gram233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram232_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram233_run box27686_2_gram233_left_eq box27686_2_gram233_right_eq box27686_2_gram234_checked box27686_2_gram241_checked

private def box27686_2_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram232_right.bind (run row27686Orientation.signs 32 0x61a52173a65363528273527382a121303210a273217321306320321021736052504121303210527321735031403132709230321087a375a3a1739143a371537143717031))).map Grid.toRows)
private def box27686_2_gram242_run0 : Option (Grid 12) := box27686_2_gram242_run0Rows.map Grid.ofRows
private theorem box27686_2_gram242_run0_eq : (box27686_2_gram232_right.bind (run row27686Orientation.signs 32 0x61a52173a65363528273527382a121303210a273217321306320321021736052504121303210527321735031403132709230321087a375a3a1739143a371537143717031)) = box27686_2_gram242_run0 := by decide +kernel

private def box27686_2_gram242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram242_run0.bind (run row27686Orientation.signs 2 0x61a52173))).map Grid.toRows)
private def box27686_2_gram242_run32 : Option (Grid 12) := box27686_2_gram242_run32Rows.map Grid.ofRows
private theorem box27686_2_gram242_run32_eq : (box27686_2_gram242_run0.bind (run row27686Orientation.signs 2 0x61a52173)) = box27686_2_gram242_run32 := by decide +kernel

private theorem box27686_2_gram242_run : box27686_2_gram232_right.bind (run row27686Orientation.signs 34 0x61a52173a65363528273527382a121303210a273217321306320321021736052504121303210527321735031403132709230321087a375a3a1739143a371537143717031) = box27686_2_gram242_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x61a52173a65363528273527382a121303210a273217321306320321021736052504121303210527321735031403132709230321087a375a3a1739143a371537143717031 box27686_2_gram242_run0_eq (box27686_2_gram242_run32_eq)

private def box27686_2_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram242_run32 0 0 1 10 (171890019007793) false).map Grid.toRows)
private def box27686_2_gram242_left : Option (Grid 12) := box27686_2_gram242_leftRows.map Grid.ofRows
private theorem box27686_2_gram242_left_eq : splitChild? row27686Orientation.signs box27686_2_gram242_run32 0 0 1 10 (171890019007793) false = box27686_2_gram242_left := by decide +kernel

private def box27686_2_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram242_run32 0 0 1 10 (171890019007793) true).map Grid.toRows)
private def box27686_2_gram242_right : Option (Grid 12) := box27686_2_gram242_rightRows.map Grid.ofRows
private theorem box27686_2_gram242_right_eq : splitChild? row27686Orientation.signs box27686_2_gram242_run32 0 0 1 10 (171890019007793) true = box27686_2_gram242_right := by decide +kernel

private def box27686_2_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram242_left.bind (run row27686Orientation.signs 32 0x8261862186b99840961090a3849361a5a651a621a940984061a590a38493a2736052a651a621a94098402130321061a590a38493a27352732173a621a9409840213032108493a273217376a2a651a051504198402130321061a580a3217384715471a651a031a6212130321061a587a375a3a2732173a341a6212130321084a72173807387a1a47121303210))).map Grid.toRows)
private def box27686_2_gram243_run0 : Option (Grid 12) := box27686_2_gram243_run0Rows.map Grid.ofRows
private theorem box27686_2_gram243_run0_eq : (box27686_2_gram242_left.bind (run row27686Orientation.signs 32 0x8261862186b99840961090a3849361a5a651a621a940984061a590a38493a2736052a651a621a94098402130321061a590a38493a27352732173a621a9409840213032108493a273217376a2a651a051504198402130321061a580a3217384715471a651a031a6212130321061a587a375a3a2732173a341a6212130321084a72173807387a1a47121303210)) = box27686_2_gram243_run0 := by decide +kernel

private def box27686_2_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram243_run0.bind (run row27686Orientation.signs 32 0x8261862186b99840961090a3849361a5a651a621a940984061a590a38493a2736052a651a621a94098402130321061a590a38493a27352732173a621a9409840213032108493a273217376a2))).map Grid.toRows)
private def box27686_2_gram243_run32 : Option (Grid 12) := box27686_2_gram243_run32Rows.map Grid.ofRows
private theorem box27686_2_gram243_run32_eq : (box27686_2_gram243_run0.bind (run row27686Orientation.signs 32 0x8261862186b99840961090a3849361a5a651a621a940984061a590a38493a2736052a651a621a94098402130321061a590a38493a27352732173a621a9409840213032108493a273217376a2)) = box27686_2_gram243_run32 := by decide +kernel

private def box27686_2_gram243_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram243_run32.bind (run row27686Orientation.signs 6 0x8261862186b99840961090a3))).map Grid.toRows)
private def box27686_2_gram243_run64 : Option (Grid 12) := box27686_2_gram243_run64Rows.map Grid.ofRows
private theorem box27686_2_gram243_run64_eq : (box27686_2_gram243_run32.bind (run row27686Orientation.signs 6 0x8261862186b99840961090a3)) = box27686_2_gram243_run64 := by decide +kernel

private theorem box27686_2_gram243_run : box27686_2_gram242_left.bind (run row27686Orientation.signs 70 0x8261862186b99840961090a3849361a5a651a621a940984061a590a38493a2736052a651a621a94098402130321061a590a38493a27352732173a621a9409840213032108493a273217376a2a651a051504198402130321061a580a3217384715471a651a031a6212130321061a587a375a3a2732173a341a6212130321084a72173807387a1a47121303210) = box27686_2_gram243_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x8261862186b99840961090a3849361a5a651a621a940984061a590a38493a2736052a651a621a94098402130321061a590a38493a27352732173a621a9409840213032108493a273217376a2a651a051504198402130321061a580a3217384715471a651a031a6212130321061a587a375a3a2732173a341a6212130321084a72173807387a1a47121303210 box27686_2_gram243_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x8261862186b99840961090a3849361a5a651a621a940984061a590a38493a2736052a651a621a94098402130321061a590a38493a27352732173a621a9409840213032108493a273217376a2 box27686_2_gram243_run32_eq (box27686_2_gram243_run64_eq))

private def box27686_2_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram243_run64 0 0 3 7 (-1872162220327) false).map Grid.toRows)
private def box27686_2_gram243_left : Option (Grid 12) := box27686_2_gram243_leftRows.map Grid.ofRows
private theorem box27686_2_gram243_left_eq : splitChild? row27686Orientation.signs box27686_2_gram243_run64 0 0 3 7 (-1872162220327) false = box27686_2_gram243_left := by decide +kernel

private def box27686_2_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram243_run64 0 0 3 7 (-1872162220327) true).map Grid.toRows)
private def box27686_2_gram243_right : Option (Grid 12) := box27686_2_gram243_rightRows.map Grid.ofRows
private theorem box27686_2_gram243_right_eq : splitChild? row27686Orientation.signs box27686_2_gram243_run64 0 0 3 7 (-1872162220327) true = box27686_2_gram243_right := by decide +kernel

private def box27686_2_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram243_left.bind (run row27686Orientation.signs 32 0x869396836372986186217621632121309610321086b996b898b661a582a1967197419731a621862176216021984091402130321090a382732173a0738073914343717031))).map Grid.toRows)
private def box27686_2_gram244_run0 : Option (Grid 12) := box27686_2_gram244_run0Rows.map Grid.ofRows
private theorem box27686_2_gram244_run0_eq : (box27686_2_gram243_left.bind (run row27686Orientation.signs 32 0x869396836372986186217621632121309610321086b996b898b661a582a1967197419731a621862176216021984091402130321090a382732173a0738073914343717031)) = box27686_2_gram244_run0 := by decide +kernel

private def box27686_2_gram244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram244_run0.bind (run row27686Orientation.signs 2 0x86939683))).map Grid.toRows)
private def box27686_2_gram244_run32 : Option (Grid 12) := box27686_2_gram244_run32Rows.map Grid.ofRows
private theorem box27686_2_gram244_run32_eq : (box27686_2_gram244_run0.bind (run row27686Orientation.signs 2 0x86939683)) = box27686_2_gram244_run32 := by decide +kernel

private theorem box27686_2_gram244_run : box27686_2_gram243_left.bind (run row27686Orientation.signs 34 0x869396836372986186217621632121309610321086b996b898b661a582a1967197419731a621862176216021984091402130321090a382732173a0738073914343717031) = box27686_2_gram244_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x869396836372986186217621632121309610321086b996b898b661a582a1967197419731a621862176216021984091402130321090a382732173a0738073914343717031 box27686_2_gram244_run0_eq (box27686_2_gram244_run32_eq)

def box27686_2_gram244 : Tree 12 := .close 34 0x869396836372986186217621632121309610321086b996b898b661a582a1967197419731a621862176216021984091402130321090a382732173a0738073914343717031
private theorem box27686_2_gram244_checked : box27686_2_gram244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram243_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram244_run (by decide +kernel)

private def box27686_2_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram243_right.bind (run row27686Orientation.signs 32 0x529696a5957492a3a693a2735273a9539753a382956263718261a6516321a940954021309610321086b996b898b661a592a390a3a273827352732173605276325471a051a62186216321a940984021309610321087a375a390a3a273827352732173a073807350737031))).map Grid.toRows)
private def box27686_2_gram245_run0 : Option (Grid 12) := box27686_2_gram245_run0Rows.map Grid.ofRows
private theorem box27686_2_gram245_run0_eq : (box27686_2_gram243_right.bind (run row27686Orientation.signs 32 0x529696a5957492a3a693a2735273a9539753a382956263718261a6516321a940954021309610321086b996b898b661a592a390a3a273827352732173605276325471a051a62186216321a940984021309610321087a375a390a3a273827352732173a073807350737031)) = box27686_2_gram245_run0 := by decide +kernel

private def box27686_2_gram245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram245_run0.bind (run row27686Orientation.signs 21 0x529696a5957492a3a693a2735273a9539753a382956263718261a6516321a940954021309610321086b9))).map Grid.toRows)
private def box27686_2_gram245_run32 : Option (Grid 12) := box27686_2_gram245_run32Rows.map Grid.ofRows
private theorem box27686_2_gram245_run32_eq : (box27686_2_gram245_run0.bind (run row27686Orientation.signs 21 0x529696a5957492a3a693a2735273a9539753a382956263718261a6516321a940954021309610321086b9)) = box27686_2_gram245_run32 := by decide +kernel

private theorem box27686_2_gram245_run : box27686_2_gram243_right.bind (run row27686Orientation.signs 53 0x529696a5957492a3a693a2735273a9539753a382956263718261a6516321a940954021309610321086b996b898b661a592a390a3a273827352732173605276325471a051a62186216321a940984021309610321087a375a390a3a273827352732173a073807350737031) = box27686_2_gram245_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x529696a5957492a3a693a2735273a9539753a382956263718261a6516321a940954021309610321086b996b898b661a592a390a3a273827352732173605276325471a051a62186216321a940984021309610321087a375a390a3a273827352732173a073807350737031 box27686_2_gram245_run0_eq (box27686_2_gram245_run32_eq)

def box27686_2_gram245 : Tree 12 := .close 53 0x529696a5957492a3a693a2735273a9539753a382956263718261a6516321a940954021309610321086b996b898b661a592a390a3a273827352732173605276325471a051a62186216321a940984021309610321087a375a390a3a273827352732173a073807350737031
private theorem box27686_2_gram245_checked : box27686_2_gram245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram243_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram245_run (by decide +kernel)

def box27686_2_gram243 : Tree 12 := .split 70 0x8261862186b99840961090a3849361a5a651a621a940984061a590a38493a2736052a651a621a94098402130321061a590a38493a27352732173a621a9409840213032108493a273217376a2a651a051504198402130321061a580a3217384715471a651a031a6212130321061a587a375a3a2732173a341a6212130321084a72173807387a1a47121303210 3 7 (-1872162220327) box27686_2_gram244 box27686_2_gram245
private theorem box27686_2_gram243_checked : box27686_2_gram243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram242_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram243_run box27686_2_gram243_left_eq box27686_2_gram243_right_eq box27686_2_gram244_checked box27686_2_gram245_checked

private def box27686_2_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram242_right.bind (run row27686Orientation.signs 32 0x9265957497a396a375a392a352a3a693a273a9539543956263525471a371537196a092a0a940321063b8a675b375b79497a375a392a352a371a321a390a3a983b783a27352732173a073605287a173a1a371a931a431a0318621a32121303210))).map Grid.toRows)
private def box27686_2_gram246_run0 : Option (Grid 12) := box27686_2_gram246_run0Rows.map Grid.ofRows
private theorem box27686_2_gram246_run0_eq : (box27686_2_gram242_right.bind (run row27686Orientation.signs 32 0x9265957497a396a375a392a352a3a693a273a9539543956263525471a371537196a092a0a940321063b8a675b375b79497a375a392a352a371a321a390a3a983b783a27352732173a073605287a173a1a371a931a431a0318621a32121303210)) = box27686_2_gram246_run0 := by decide +kernel

private def box27686_2_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram246_run0.bind (run row27686Orientation.signs 16 0x9265957497a396a375a392a352a3a693a273a9539543956263525471a3715371))).map Grid.toRows)
private def box27686_2_gram246_run32 : Option (Grid 12) := box27686_2_gram246_run32Rows.map Grid.ofRows
private theorem box27686_2_gram246_run32_eq : (box27686_2_gram246_run0.bind (run row27686Orientation.signs 16 0x9265957497a396a375a392a352a3a693a273a9539543956263525471a3715371)) = box27686_2_gram246_run32 := by decide +kernel

private theorem box27686_2_gram246_run : box27686_2_gram242_right.bind (run row27686Orientation.signs 48 0x9265957497a396a375a392a352a3a693a273a9539543956263525471a371537196a092a0a940321063b8a675b375b79497a375a392a352a371a321a390a3a983b783a27352732173a073605287a173a1a371a931a431a0318621a32121303210) = box27686_2_gram246_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x9265957497a396a375a392a352a3a693a273a9539543956263525471a371537196a092a0a940321063b8a675b375b79497a375a392a352a371a321a390a3a983b783a27352732173a073605287a173a1a371a931a431a0318621a32121303210 box27686_2_gram246_run0_eq (box27686_2_gram246_run32_eq)

def box27686_2_gram246 : Tree 12 := .close 48 0x9265957497a396a375a392a352a3a693a273a9539543956263525471a371537196a092a0a940321063b8a675b375b79497a375a392a352a371a321a390a3a983b783a27352732173a073605287a173a1a371a931a431a0318621a32121303210
private theorem box27686_2_gram246_checked : box27686_2_gram246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram242_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram246_run (by decide +kernel)

def box27686_2_gram242 : Tree 12 := .split 34 0x61a52173a65363528273527382a121303210a273217321306320321021736052504121303210527321735031403132709230321087a375a3a1739143a371537143717031 1 10 (171890019007793) box27686_2_gram243 box27686_2_gram246
private theorem box27686_2_gram242_checked : box27686_2_gram242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram232_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram242_run box27686_2_gram242_left_eq box27686_2_gram242_right_eq box27686_2_gram243_checked box27686_2_gram246_checked

def box27686_2_gram232 : Tree 12 := .split 5 0x213095415471a93175a3 1 7 (-85803722768117) box27686_2_gram233 box27686_2_gram242
private theorem box27686_2_gram232_checked : box27686_2_gram232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram224_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram232_run box27686_2_gram232_left_eq box27686_2_gram232_right_eq box27686_2_gram233_checked box27686_2_gram242_checked

def box27686_2_gram224 : Tree 12 := .split 5 0x437575a154a1a471a351 3 7 (-14002409233223) box27686_2_gram225 box27686_2_gram232
theorem box27686_2_gram224_checked : box27686_2_gram224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram184_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram224_run box27686_2_gram224_left_eq box27686_2_gram224_right_eq box27686_2_gram225_checked box27686_2_gram232_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
