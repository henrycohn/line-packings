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
private theorem box27686_29_gram304_run : box27686_29_gram292_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram292_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram292_right

private def box27686_29_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram292_right 0 0 3 7 (-49098877097051) false).map Grid.toRows)
private def box27686_29_gram304_left : Option (Grid 12) := box27686_29_gram304_leftRows.map Grid.ofRows
private theorem box27686_29_gram304_left_eq : splitChild? row27686Orientation.signs box27686_29_gram292_right 0 0 3 7 (-49098877097051) false = box27686_29_gram304_left := by decide +kernel

private def box27686_29_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram292_right 0 0 3 7 (-49098877097051) true).map Grid.toRows)
private def box27686_29_gram304_right : Option (Grid 12) := box27686_29_gram304_rightRows.map Grid.ofRows
private theorem box27686_29_gram304_right_eq : splitChild? row27686Orientation.signs box27686_29_gram292_right 0 0 3 7 (-49098877097051) true = box27686_29_gram304_right := by decide +kernel

private def box27686_29_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram304_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box27686_29_gram305_run0 : Option (Grid 12) := box27686_29_gram305_run0Rows.map Grid.ofRows
private theorem box27686_29_gram305_run0_eq : (box27686_29_gram304_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_29_gram305_run0 := by decide +kernel

private theorem box27686_29_gram305_run : box27686_29_gram304_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_29_gram305_run0 :=
  box27686_29_gram305_run0_eq

private def box27686_29_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram305_run0 0 0 1 10 (96827986068339) false).map Grid.toRows)
private def box27686_29_gram305_left : Option (Grid 12) := box27686_29_gram305_leftRows.map Grid.ofRows
private theorem box27686_29_gram305_left_eq : splitChild? row27686Orientation.signs box27686_29_gram305_run0 0 0 1 10 (96827986068339) false = box27686_29_gram305_left := by decide +kernel

private def box27686_29_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram305_run0 0 0 1 10 (96827986068339) true).map Grid.toRows)
private def box27686_29_gram305_right : Option (Grid 12) := box27686_29_gram305_rightRows.map Grid.ofRows
private theorem box27686_29_gram305_right_eq : splitChild? row27686Orientation.signs box27686_29_gram305_run0 0 0 1 10 (96827986068339) true = box27686_29_gram305_right := by decide +kernel

private def box27686_29_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram305_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_29_gram306_run0 : Option (Grid 12) := box27686_29_gram306_run0Rows.map Grid.ofRows
private theorem box27686_29_gram306_run0_eq : (box27686_29_gram305_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_29_gram306_run0 := by decide +kernel

private theorem box27686_29_gram306_run : box27686_29_gram305_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_29_gram306_run0 :=
  box27686_29_gram306_run0_eq

private def box27686_29_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram306_run0 0 0 1 7 (-96827986068340) false).map Grid.toRows)
private def box27686_29_gram306_left : Option (Grid 12) := box27686_29_gram306_leftRows.map Grid.ofRows
private theorem box27686_29_gram306_left_eq : splitChild? row27686Orientation.signs box27686_29_gram306_run0 0 0 1 7 (-96827986068340) false = box27686_29_gram306_left := by decide +kernel

private def box27686_29_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram306_run0 0 0 1 7 (-96827986068340) true).map Grid.toRows)
private def box27686_29_gram306_right : Option (Grid 12) := box27686_29_gram306_rightRows.map Grid.ofRows
private theorem box27686_29_gram306_right_eq : splitChild? row27686Orientation.signs box27686_29_gram306_run0 0 0 1 7 (-96827986068340) true = box27686_29_gram306_right := by decide +kernel

private def box27686_29_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram306_left.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_29_gram307_run0 : Option (Grid 12) := box27686_29_gram307_run0Rows.map Grid.ofRows
private theorem box27686_29_gram307_run0_eq : (box27686_29_gram306_left.bind (run row27686Orientation.signs 1 0x7341)) = box27686_29_gram307_run0 := by decide +kernel

private theorem box27686_29_gram307_run : box27686_29_gram306_left.bind (run row27686Orientation.signs 1 0x7341) = box27686_29_gram307_run0 :=
  box27686_29_gram307_run0_eq

def box27686_29_gram307 : Tree 12 := .close 1 0x7341
private theorem box27686_29_gram307_checked : box27686_29_gram307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram306_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram307_run (by decide +kernel)

private def box27686_29_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram306_right.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_29_gram308_run0 : Option (Grid 12) := box27686_29_gram308_run0Rows.map Grid.ofRows
private theorem box27686_29_gram308_run0_eq : (box27686_29_gram306_right.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_29_gram308_run0 := by decide +kernel

private theorem box27686_29_gram308_run : box27686_29_gram306_right.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_29_gram308_run0 :=
  box27686_29_gram308_run0_eq

def box27686_29_gram308 : Tree 12 := .close 3 0x714343717341
private theorem box27686_29_gram308_checked : box27686_29_gram308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram306_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram308_run (by decide +kernel)

def box27686_29_gram306 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-96827986068340) box27686_29_gram307 box27686_29_gram308
private theorem box27686_29_gram306_checked : box27686_29_gram306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram305_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram306_run box27686_29_gram306_left_eq box27686_29_gram306_right_eq box27686_29_gram307_checked box27686_29_gram308_checked

private def box27686_29_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram305_right.bind (run row27686Orientation.signs 9 0x31747341714343717341437575a154a1a471))).map Grid.toRows)
private def box27686_29_gram309_run0 : Option (Grid 12) := box27686_29_gram309_run0Rows.map Grid.ofRows
private theorem box27686_29_gram309_run0_eq : (box27686_29_gram305_right.bind (run row27686Orientation.signs 9 0x31747341714343717341437575a154a1a471)) = box27686_29_gram309_run0 := by decide +kernel

private theorem box27686_29_gram309_run : box27686_29_gram305_right.bind (run row27686Orientation.signs 9 0x31747341714343717341437575a154a1a471) = box27686_29_gram309_run0 :=
  box27686_29_gram309_run0_eq

def box27686_29_gram309 : Tree 12 := .close 9 0x31747341714343717341437575a154a1a471
private theorem box27686_29_gram309_checked : box27686_29_gram309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram305_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram309_run (by decide +kernel)

def box27686_29_gram305 : Tree 12 := .split 1 0x75a3 1 10 (96827986068339) box27686_29_gram306 box27686_29_gram309
private theorem box27686_29_gram305_checked : box27686_29_gram305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram304_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram305_run box27686_29_gram305_left_eq box27686_29_gram305_right_eq box27686_29_gram306_checked box27686_29_gram309_checked

private theorem box27686_29_gram310_run : box27686_29_gram304_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram304_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram304_right

private def box27686_29_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram304_right 0 0 1 10 (96827986068339) false).map Grid.toRows)
private def box27686_29_gram310_left : Option (Grid 12) := box27686_29_gram310_leftRows.map Grid.ofRows
private theorem box27686_29_gram310_left_eq : splitChild? row27686Orientation.signs box27686_29_gram304_right 0 0 1 10 (96827986068339) false = box27686_29_gram310_left := by decide +kernel

private def box27686_29_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram304_right 0 0 1 10 (96827986068339) true).map Grid.toRows)
private def box27686_29_gram310_right : Option (Grid 12) := box27686_29_gram310_rightRows.map Grid.ofRows
private theorem box27686_29_gram310_right_eq : splitChild? row27686Orientation.signs box27686_29_gram304_right 0 0 1 10 (96827986068339) true = box27686_29_gram310_right := by decide +kernel

private def box27686_29_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram310_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_29_gram311_run0 : Option (Grid 12) := box27686_29_gram311_run0Rows.map Grid.ofRows
private theorem box27686_29_gram311_run0_eq : (box27686_29_gram310_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_29_gram311_run0 := by decide +kernel

private theorem box27686_29_gram311_run : box27686_29_gram310_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_29_gram311_run0 :=
  box27686_29_gram311_run0_eq

private def box27686_29_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram311_run0 0 0 1 7 (-96827986068340) false).map Grid.toRows)
private def box27686_29_gram311_left : Option (Grid 12) := box27686_29_gram311_leftRows.map Grid.ofRows
private theorem box27686_29_gram311_left_eq : splitChild? row27686Orientation.signs box27686_29_gram311_run0 0 0 1 7 (-96827986068340) false = box27686_29_gram311_left := by decide +kernel

private def box27686_29_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram311_run0 0 0 1 7 (-96827986068340) true).map Grid.toRows)
private def box27686_29_gram311_right : Option (Grid 12) := box27686_29_gram311_rightRows.map Grid.ofRows
private theorem box27686_29_gram311_right_eq : splitChild? row27686Orientation.signs box27686_29_gram311_run0 0 0 1 7 (-96827986068340) true = box27686_29_gram311_right := by decide +kernel

private def box27686_29_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram311_left.bind (run row27686Orientation.signs 24 0x81a7817487a187418174849387a1984084938173807387a198718471817387a197417341843187a39143a37143717031))).map Grid.toRows)
private def box27686_29_gram312_run0 : Option (Grid 12) := box27686_29_gram312_run0Rows.map Grid.ofRows
private theorem box27686_29_gram312_run0_eq : (box27686_29_gram311_left.bind (run row27686Orientation.signs 24 0x81a7817487a187418174849387a1984084938173807387a198718471817387a197417341843187a39143a37143717031)) = box27686_29_gram312_run0 := by decide +kernel

private theorem box27686_29_gram312_run : box27686_29_gram311_left.bind (run row27686Orientation.signs 24 0x81a7817487a187418174849387a1984084938173807387a198718471817387a197417341843187a39143a37143717031) = box27686_29_gram312_run0 :=
  box27686_29_gram312_run0_eq

def box27686_29_gram312 : Tree 12 := .close 24 0x81a7817487a187418174849387a1984084938173807387a198718471817387a197417341843187a39143a37143717031
private theorem box27686_29_gram312_checked : box27686_29_gram312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram311_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram312_run (by decide +kernel)

private def box27686_29_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram311_right.bind (run row27686Orientation.signs 10 0x98314031914387a14371437587a35471a3715371))).map Grid.toRows)
private def box27686_29_gram313_run0 : Option (Grid 12) := box27686_29_gram313_run0Rows.map Grid.ofRows
private theorem box27686_29_gram313_run0_eq : (box27686_29_gram311_right.bind (run row27686Orientation.signs 10 0x98314031914387a14371437587a35471a3715371)) = box27686_29_gram313_run0 := by decide +kernel

private theorem box27686_29_gram313_run : box27686_29_gram311_right.bind (run row27686Orientation.signs 10 0x98314031914387a14371437587a35471a3715371) = box27686_29_gram313_run0 :=
  box27686_29_gram313_run0_eq

private def box27686_29_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram313_run0 0 0 3 7 (-37352136240708) false).map Grid.toRows)
private def box27686_29_gram313_left : Option (Grid 12) := box27686_29_gram313_leftRows.map Grid.ofRows
private theorem box27686_29_gram313_left_eq : splitChild? row27686Orientation.signs box27686_29_gram313_run0 0 0 3 7 (-37352136240708) false = box27686_29_gram313_left := by decide +kernel

private def box27686_29_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram313_run0 0 0 3 7 (-37352136240708) true).map Grid.toRows)
private def box27686_29_gram313_right : Option (Grid 12) := box27686_29_gram313_rightRows.map Grid.ofRows
private theorem box27686_29_gram313_right_eq : splitChild? row27686Orientation.signs box27686_29_gram313_run0 0 0 3 7 (-37352136240708) true = box27686_29_gram313_right := by decide +kernel

private def box27686_29_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram313_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_29_gram314_run0 : Option (Grid 12) := box27686_29_gram314_run0Rows.map Grid.ofRows
private theorem box27686_29_gram314_run0_eq : (box27686_29_gram313_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_29_gram314_run0 := by decide +kernel

private theorem box27686_29_gram314_run : box27686_29_gram313_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_29_gram314_run0 :=
  box27686_29_gram314_run0_eq

def box27686_29_gram314 : Tree 12 := .close 1 0x3174
private theorem box27686_29_gram314_checked : box27686_29_gram314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram313_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram314_run (by decide +kernel)

private def box27686_29_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram313_right.bind (run row27686Orientation.signs 32 0xb1933210b39870949174978398738173217387a197418741914090839873817387a1809191749783817387a1874197312130917484939783817387a18471984084938173807387a184713270847381737031))).map Grid.toRows)
private def box27686_29_gram315_run0 : Option (Grid 12) := box27686_29_gram315_run0Rows.map Grid.ofRows
private theorem box27686_29_gram315_run0_eq : (box27686_29_gram313_right.bind (run row27686Orientation.signs 32 0xb1933210b39870949174978398738173217387a197418741914090839873817387a1809191749783817387a1874197312130917484939783817387a18471984084938173807387a184713270847381737031)) = box27686_29_gram315_run0 := by decide +kernel

private def box27686_29_gram315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram315_run0.bind (run row27686Orientation.signs 9 0xb1933210b398709491749783987381732173))).map Grid.toRows)
private def box27686_29_gram315_run32 : Option (Grid 12) := box27686_29_gram315_run32Rows.map Grid.ofRows
private theorem box27686_29_gram315_run32_eq : (box27686_29_gram315_run0.bind (run row27686Orientation.signs 9 0xb1933210b398709491749783987381732173)) = box27686_29_gram315_run32 := by decide +kernel

private theorem box27686_29_gram315_run : box27686_29_gram313_right.bind (run row27686Orientation.signs 41 0xb1933210b39870949174978398738173217387a197418741914090839873817387a1809191749783817387a1874197312130917484939783817387a18471984084938173807387a184713270847381737031) = box27686_29_gram315_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb1933210b39870949174978398738173217387a197418741914090839873817387a1809191749783817387a1874197312130917484939783817387a18471984084938173807387a184713270847381737031 box27686_29_gram315_run0_eq (box27686_29_gram315_run32_eq)

private def box27686_29_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram315_run32 0 0 1 7 (-85577842500924) false).map Grid.toRows)
private def box27686_29_gram315_left : Option (Grid 12) := box27686_29_gram315_leftRows.map Grid.ofRows
private theorem box27686_29_gram315_left_eq : splitChild? row27686Orientation.signs box27686_29_gram315_run32 0 0 1 7 (-85577842500924) false = box27686_29_gram315_left := by decide +kernel

private def box27686_29_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram315_run32 0 0 1 7 (-85577842500924) true).map Grid.toRows)
private def box27686_29_gram315_right : Option (Grid 12) := box27686_29_gram315_rightRows.map Grid.ofRows
private theorem box27686_29_gram315_right_eq : splitChild? row27686Orientation.signs box27686_29_gram315_run32 0 0 1 7 (-85577842500924) true = box27686_29_gram315_right := by decide +kernel

private def box27686_29_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram315_left.bind (run row27686Orientation.signs 10 0xa187a1848174849387a1a481a471847143718741))).map Grid.toRows)
private def box27686_29_gram316_run0 : Option (Grid 12) := box27686_29_gram316_run0Rows.map Grid.ofRows
private theorem box27686_29_gram316_run0_eq : (box27686_29_gram315_left.bind (run row27686Orientation.signs 10 0xa187a1848174849387a1a481a471847143718741)) = box27686_29_gram316_run0 := by decide +kernel

private theorem box27686_29_gram316_run : box27686_29_gram315_left.bind (run row27686Orientation.signs 10 0xa187a1848174849387a1a481a471847143718741) = box27686_29_gram316_run0 :=
  box27686_29_gram316_run0_eq

def box27686_29_gram316 : Tree 12 := .close 10 0xa187a1848174849387a1a481a471847143718741
private theorem box27686_29_gram316_checked : box27686_29_gram316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram315_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram316_run (by decide +kernel)

private def box27686_29_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram315_right.bind (run row27686Orientation.signs 32 0xb763b7537653b5626352b732753263203210b39852b6b265b2849873b573827352732173605287a1b781b48142818471874121303210b398b198b387428752b6b794b284917497839873b573827352738173217387a1b781b48142818471974187415041914021303210b398b198b3874287b794b1849174978390839873827381732173807387a18471547153719741874140319140213032109174849397839083987381732173807387a175a18091437197418741703132702130))).map Grid.toRows)
private def box27686_29_gram317_run0 : Option (Grid 12) := box27686_29_gram317_run0Rows.map Grid.ofRows
private theorem box27686_29_gram317_run0_eq : (box27686_29_gram315_right.bind (run row27686Orientation.signs 32 0xb763b7537653b5626352b732753263203210b39852b6b265b2849873b573827352732173605287a1b781b48142818471874121303210b398b198b387428752b6b794b284917497839873b573827352738173217387a1b781b48142818471974187415041914021303210b398b198b3874287b794b1849174978390839873827381732173807387a18471547153719741874140319140213032109174849397839083987381732173807387a175a18091437197418741703132702130)) = box27686_29_gram317_run0 := by decide +kernel

private def box27686_29_gram317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram317_run0.bind (run row27686Orientation.signs 32 0xb763b7537653b5626352b732753263203210b39852b6b265b2849873b573827352732173605287a1b781b48142818471874121303210b398b198b387428752b6b794b284917497839873b573827352738173217387a1b781b48142818471974187415041914021303210b398b198b3874287b794b184917497839083))).map Grid.toRows)
private def box27686_29_gram317_run32 : Option (Grid 12) := box27686_29_gram317_run32Rows.map Grid.ofRows
private theorem box27686_29_gram317_run32_eq : (box27686_29_gram317_run0.bind (run row27686Orientation.signs 32 0xb763b7537653b5626352b732753263203210b39852b6b265b2849873b573827352732173605287a1b781b48142818471874121303210b398b198b387428752b6b794b284917497839873b573827352738173217387a1b781b48142818471974187415041914021303210b398b198b3874287b794b184917497839083)) = box27686_29_gram317_run32 := by decide +kernel

private def box27686_29_gram317_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram317_run32.bind (run row27686Orientation.signs 30 0xb763b7537653b5626352b732753263203210b39852b6b265b2849873b573827352732173605287a1b781b48142818471874121303210b398b198b387))).map Grid.toRows)
private def box27686_29_gram317_run64 : Option (Grid 12) := box27686_29_gram317_run64Rows.map Grid.ofRows
private theorem box27686_29_gram317_run64_eq : (box27686_29_gram317_run32.bind (run row27686Orientation.signs 30 0xb763b7537653b5626352b732753263203210b39852b6b265b2849873b573827352732173605287a1b781b48142818471874121303210b398b198b387)) = box27686_29_gram317_run64 := by decide +kernel

private theorem box27686_29_gram317_run : box27686_29_gram315_right.bind (run row27686Orientation.signs 94 0xb763b7537653b5626352b732753263203210b39852b6b265b2849873b573827352732173605287a1b781b48142818471874121303210b398b198b387428752b6b794b284917497839873b573827352738173217387a1b781b48142818471974187415041914021303210b398b198b3874287b794b1849174978390839873827381732173807387a18471547153719741874140319140213032109174849397839083987381732173807387a175a18091437197418741703132702130) = box27686_29_gram317_run64 :=
  run_from_eq row27686Orientation.signs 32 62 0xb763b7537653b5626352b732753263203210b39852b6b265b2849873b573827352732173605287a1b781b48142818471874121303210b398b198b387428752b6b794b284917497839873b573827352738173217387a1b781b48142818471974187415041914021303210b398b198b3874287b794b1849174978390839873827381732173807387a18471547153719741874140319140213032109174849397839083987381732173807387a175a18091437197418741703132702130 box27686_29_gram317_run0_eq (run_from_eq row27686Orientation.signs 32 30 0xb763b7537653b5626352b732753263203210b39852b6b265b2849873b573827352732173605287a1b781b48142818471874121303210b398b198b387428752b6b794b284917497839873b573827352738173217387a1b781b48142818471974187415041914021303210b398b198b3874287b794b184917497839083 box27686_29_gram317_run32_eq (box27686_29_gram317_run64_eq))

def box27686_29_gram317 : Tree 12 := .close 94 0xb763b7537653b5626352b732753263203210b39852b6b265b2849873b573827352732173605287a1b781b48142818471874121303210b398b198b387428752b6b794b284917497839873b573827352738173217387a1b781b48142818471974187415041914021303210b398b198b3874287b794b1849174978390839873827381732173807387a18471547153719741874140319140213032109174849397839083987381732173807387a175a18091437197418741703132702130
private theorem box27686_29_gram317_checked : box27686_29_gram317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram315_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram317_run (by decide +kernel)

def box27686_29_gram315 : Tree 12 := .split 41 0xb1933210b39870949174978398738173217387a197418741914090839873817387a1809191749783817387a1874197312130917484939783817387a18471984084938173807387a184713270847381737031 1 7 (-85577842500924) box27686_29_gram316 box27686_29_gram317
private theorem box27686_29_gram315_checked : box27686_29_gram315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram313_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram315_run box27686_29_gram315_left_eq box27686_29_gram315_right_eq box27686_29_gram316_checked box27686_29_gram317_checked

def box27686_29_gram313 : Tree 12 := .split 10 0x98314031914387a14371437587a35471a3715371 3 7 (-37352136240708) box27686_29_gram314 box27686_29_gram315
private theorem box27686_29_gram313_checked : box27686_29_gram313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram311_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram313_run box27686_29_gram313_left_eq box27686_29_gram313_right_eq box27686_29_gram314_checked box27686_29_gram315_checked

def box27686_29_gram311 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-96827986068340) box27686_29_gram312 box27686_29_gram313
private theorem box27686_29_gram311_checked : box27686_29_gram311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram310_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram311_run box27686_29_gram311_left_eq box27686_29_gram311_right_eq box27686_29_gram312_checked box27686_29_gram313_checked

private def box27686_29_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram310_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_29_gram318_run0 : Option (Grid 12) := box27686_29_gram318_run0Rows.map Grid.ofRows
private theorem box27686_29_gram318_run0_eq : (box27686_29_gram310_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_29_gram318_run0 := by decide +kernel

private theorem box27686_29_gram318_run : box27686_29_gram310_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_29_gram318_run0 :=
  box27686_29_gram318_run0_eq

private def box27686_29_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram318_run0 0 0 1 7 (-96827986068340) false).map Grid.toRows)
private def box27686_29_gram318_left : Option (Grid 12) := box27686_29_gram318_leftRows.map Grid.ofRows
private theorem box27686_29_gram318_left_eq : splitChild? row27686Orientation.signs box27686_29_gram318_run0 0 0 1 7 (-96827986068340) false = box27686_29_gram318_left := by decide +kernel

private def box27686_29_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram318_run0 0 0 1 7 (-96827986068340) true).map Grid.toRows)
private def box27686_29_gram318_right : Option (Grid 12) := box27686_29_gram318_rightRows.map Grid.ofRows
private theorem box27686_29_gram318_right_eq : splitChild? row27686Orientation.signs box27686_29_gram318_run0 0 0 1 7 (-96827986068340) true = box27686_29_gram318_right := by decide +kernel

private def box27686_29_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram318_left.bind (run row27686Orientation.signs 8 0x97418431403187a3a0739143a3714371))).map Grid.toRows)
private def box27686_29_gram319_run0 : Option (Grid 12) := box27686_29_gram319_run0Rows.map Grid.ofRows
private theorem box27686_29_gram319_run0_eq : (box27686_29_gram318_left.bind (run row27686Orientation.signs 8 0x97418431403187a3a0739143a3714371)) = box27686_29_gram319_run0 := by decide +kernel

private theorem box27686_29_gram319_run : box27686_29_gram318_left.bind (run row27686Orientation.signs 8 0x97418431403187a3a0739143a3714371) = box27686_29_gram319_run0 :=
  box27686_29_gram319_run0_eq

private def box27686_29_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram319_run0 0 0 1 10 (108078129635756) false).map Grid.toRows)
private def box27686_29_gram319_left : Option (Grid 12) := box27686_29_gram319_leftRows.map Grid.ofRows
private theorem box27686_29_gram319_left_eq : splitChild? row27686Orientation.signs box27686_29_gram319_run0 0 0 1 10 (108078129635756) false = box27686_29_gram319_left := by decide +kernel

private def box27686_29_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram319_run0 0 0 1 10 (108078129635756) true).map Grid.toRows)
private def box27686_29_gram319_right : Option (Grid 12) := box27686_29_gram319_rightRows.map Grid.ofRows
private theorem box27686_29_gram319_right_eq : splitChild? row27686Orientation.signs box27686_29_gram319_run0 0 0 1 10 (108078129635756) true = box27686_29_gram319_right := by decide +kernel

private def box27686_29_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram319_left.bind (run row27686Orientation.signs 9 0x984080a3849398718471a341a04187a1a471))).map Grid.toRows)
private def box27686_29_gram320_run0 : Option (Grid 12) := box27686_29_gram320_run0Rows.map Grid.ofRows
private theorem box27686_29_gram320_run0_eq : (box27686_29_gram319_left.bind (run row27686Orientation.signs 9 0x984080a3849398718471a341a04187a1a471)) = box27686_29_gram320_run0 := by decide +kernel

private theorem box27686_29_gram320_run : box27686_29_gram319_left.bind (run row27686Orientation.signs 9 0x984080a3849398718471a341a04187a1a471) = box27686_29_gram320_run0 :=
  box27686_29_gram320_run0_eq

private def box27686_29_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram320_run0 0 0 1 7 (-108078129635757) false).map Grid.toRows)
private def box27686_29_gram320_left : Option (Grid 12) := box27686_29_gram320_leftRows.map Grid.ofRows
private theorem box27686_29_gram320_left_eq : splitChild? row27686Orientation.signs box27686_29_gram320_run0 0 0 1 7 (-108078129635757) false = box27686_29_gram320_left := by decide +kernel

private def box27686_29_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram320_run0 0 0 1 7 (-108078129635757) true).map Grid.toRows)
private def box27686_29_gram320_right : Option (Grid 12) := box27686_29_gram320_rightRows.map Grid.ofRows
private theorem box27686_29_gram320_right_eq : splitChild? row27686Orientation.signs box27686_29_gram320_run0 0 0 1 7 (-108078129635757) true = box27686_29_gram320_right := by decide +kernel

private def box27686_29_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram320_left.bind (run row27686Orientation.signs 11 0x80a4a09480a38493a9838073a471a371437173417031))).map Grid.toRows)
private def box27686_29_gram321_run0 : Option (Grid 12) := box27686_29_gram321_run0Rows.map Grid.ofRows
private theorem box27686_29_gram321_run0_eq : (box27686_29_gram320_left.bind (run row27686Orientation.signs 11 0x80a4a09480a38493a9838073a471a371437173417031)) = box27686_29_gram321_run0 := by decide +kernel

private theorem box27686_29_gram321_run : box27686_29_gram320_left.bind (run row27686Orientation.signs 11 0x80a4a09480a38493a9838073a471a371437173417031) = box27686_29_gram321_run0 :=
  box27686_29_gram321_run0_eq

def box27686_29_gram321 : Tree 12 := .close 11 0x80a4a09480a38493a9838073a471a371437173417031
private theorem box27686_29_gram321_checked : box27686_29_gram321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram320_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram321_run (by decide +kernel)

private def box27686_29_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram320_right.bind (run row27686Orientation.signs 13 0xa08480a3a341a04180414031a0948493a98384a1a471a3714371))).map Grid.toRows)
private def box27686_29_gram322_run0 : Option (Grid 12) := box27686_29_gram322_run0Rows.map Grid.ofRows
private theorem box27686_29_gram322_run0_eq : (box27686_29_gram320_right.bind (run row27686Orientation.signs 13 0xa08480a3a341a04180414031a0948493a98384a1a471a3714371)) = box27686_29_gram322_run0 := by decide +kernel

private theorem box27686_29_gram322_run : box27686_29_gram320_right.bind (run row27686Orientation.signs 13 0xa08480a3a341a04180414031a0948493a98384a1a471a3714371) = box27686_29_gram322_run0 :=
  box27686_29_gram322_run0_eq

def box27686_29_gram322 : Tree 12 := .close 13 0xa08480a3a341a04180414031a0948493a98384a1a471a3714371
private theorem box27686_29_gram322_checked : box27686_29_gram322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram320_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram322_run (by decide +kernel)

def box27686_29_gram320 : Tree 12 := .split 9 0x984080a3849398718471a341a04187a1a471 1 7 (-108078129635757) box27686_29_gram321 box27686_29_gram322
private theorem box27686_29_gram320_checked : box27686_29_gram320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram319_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram320_run box27686_29_gram320_left_eq box27686_29_gram320_right_eq box27686_29_gram321_checked box27686_29_gram322_checked

private theorem box27686_29_gram323_run : box27686_29_gram319_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram319_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram319_right

private def box27686_29_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram319_right 0 0 1 7 (-108078129635757) false).map Grid.toRows)
private def box27686_29_gram323_left : Option (Grid 12) := box27686_29_gram323_leftRows.map Grid.ofRows
private theorem box27686_29_gram323_left_eq : splitChild? row27686Orientation.signs box27686_29_gram319_right 0 0 1 7 (-108078129635757) false = box27686_29_gram323_left := by decide +kernel

private def box27686_29_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram319_right 0 0 1 7 (-108078129635757) true).map Grid.toRows)
private def box27686_29_gram323_right : Option (Grid 12) := box27686_29_gram323_rightRows.map Grid.ofRows
private theorem box27686_29_gram323_right_eq : splitChild? row27686Orientation.signs box27686_29_gram319_right 0 0 1 7 (-108078129635757) true = box27686_29_gram323_right := by decide +kernel

private def box27686_29_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram323_left.bind (run row27686Orientation.signs 18 0xa094a08480a38493a983809198718471a341a0414031974087a3a471a371437173417031))).map Grid.toRows)
private def box27686_29_gram324_run0 : Option (Grid 12) := box27686_29_gram324_run0Rows.map Grid.ofRows
private theorem box27686_29_gram324_run0_eq : (box27686_29_gram323_left.bind (run row27686Orientation.signs 18 0xa094a08480a38493a983809198718471a341a0414031974087a3a471a371437173417031)) = box27686_29_gram324_run0 := by decide +kernel

private theorem box27686_29_gram324_run : box27686_29_gram323_left.bind (run row27686Orientation.signs 18 0xa094a08480a38493a983809198718471a341a0414031974087a3a471a371437173417031) = box27686_29_gram324_run0 :=
  box27686_29_gram324_run0_eq

def box27686_29_gram324 : Tree 12 := .close 18 0xa094a08480a38493a983809198718471a341a0414031974087a3a471a371437173417031
private theorem box27686_29_gram324_checked : box27686_29_gram324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram323_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram324_run (by decide +kernel)

private def box27686_29_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram323_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b753b78187413270b7a8b5738173ba81b78184718741b398b198b794b19397839873917381739740b39887a387938493987398715371a34170314031974087a3904375a1a471a371437173417031))).map Grid.toRows)
private def box27686_29_gram325_run0 : Option (Grid 12) := box27686_29_gram325_run0Rows.map Grid.ofRows
private theorem box27686_29_gram325_run0_eq : (box27686_29_gram323_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b753b78187413270b7a8b5738173ba81b78184718741b398b198b794b19397839873917381739740b39887a387938493987398715371a34170314031974087a3904375a1a471a371437173417031)) = box27686_29_gram325_run0 := by decide +kernel

private def box27686_29_gram325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram325_run0.bind (run row27686Orientation.signs 12 0x52b6b265b573b2735273b753b78187413270b7a8b5738173))).map Grid.toRows)
private def box27686_29_gram325_run32 : Option (Grid 12) := box27686_29_gram325_run32Rows.map Grid.ofRows
private theorem box27686_29_gram325_run32_eq : (box27686_29_gram325_run0.bind (run row27686Orientation.signs 12 0x52b6b265b573b2735273b753b78187413270b7a8b5738173)) = box27686_29_gram325_run32 := by decide +kernel

private theorem box27686_29_gram325_run : box27686_29_gram323_right.bind (run row27686Orientation.signs 44 0x52b6b265b573b2735273b753b78187413270b7a8b5738173ba81b78184718741b398b198b794b19397839873917381739740b39887a387938493987398715371a34170314031974087a3904375a1a471a371437173417031) = box27686_29_gram325_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x52b6b265b573b2735273b753b78187413270b7a8b5738173ba81b78184718741b398b198b794b19397839873917381739740b39887a387938493987398715371a34170314031974087a3904375a1a471a371437173417031 box27686_29_gram325_run0_eq (box27686_29_gram325_run32_eq)

def box27686_29_gram325 : Tree 12 := .close 44 0x52b6b265b573b2735273b753b78187413270b7a8b5738173ba81b78184718741b398b198b794b19397839873917381739740b39887a387938493987398715371a34170314031974087a3904375a1a471a371437173417031
private theorem box27686_29_gram325_checked : box27686_29_gram325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram323_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram325_run (by decide +kernel)

def box27686_29_gram323 : Tree 12 := .split 0 0x0 1 7 (-108078129635757) box27686_29_gram324 box27686_29_gram325
private theorem box27686_29_gram323_checked : box27686_29_gram323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram319_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram323_run box27686_29_gram323_left_eq box27686_29_gram323_right_eq box27686_29_gram324_checked box27686_29_gram325_checked

def box27686_29_gram319 : Tree 12 := .split 8 0x97418431403187a3a0739143a3714371 1 10 (108078129635756) box27686_29_gram320 box27686_29_gram323
private theorem box27686_29_gram319_checked : box27686_29_gram319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram318_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram319_run box27686_29_gram319_left_eq box27686_29_gram319_right_eq box27686_29_gram320_checked box27686_29_gram323_checked

private def box27686_29_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram318_right.bind (run row27686Orientation.signs 6 0x923040313270957443719731))).map Grid.toRows)
private def box27686_29_gram326_run0 : Option (Grid 12) := box27686_29_gram326_run0Rows.map Grid.ofRows
private theorem box27686_29_gram326_run0_eq : (box27686_29_gram318_right.bind (run row27686Orientation.signs 6 0x923040313270957443719731)) = box27686_29_gram326_run0 := by decide +kernel

private theorem box27686_29_gram326_run : box27686_29_gram318_right.bind (run row27686Orientation.signs 6 0x923040313270957443719731) = box27686_29_gram326_run0 :=
  box27686_29_gram326_run0_eq

private def box27686_29_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram326_run0 0 0 3 7 (-37352136240708) false).map Grid.toRows)
private def box27686_29_gram326_left : Option (Grid 12) := box27686_29_gram326_leftRows.map Grid.ofRows
private theorem box27686_29_gram326_left_eq : splitChild? row27686Orientation.signs box27686_29_gram326_run0 0 0 3 7 (-37352136240708) false = box27686_29_gram326_left := by decide +kernel

private def box27686_29_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram326_run0 0 0 3 7 (-37352136240708) true).map Grid.toRows)
private def box27686_29_gram326_right : Option (Grid 12) := box27686_29_gram326_rightRows.map Grid.ofRows
private theorem box27686_29_gram326_right_eq : splitChild? row27686Orientation.signs box27686_29_gram326_run0 0 0 3 7 (-37352136240708) true = box27686_29_gram326_right := by decide +kernel

private def box27686_29_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram326_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_29_gram327_run0 : Option (Grid 12) := box27686_29_gram327_run0Rows.map Grid.ofRows
private theorem box27686_29_gram327_run0_eq : (box27686_29_gram326_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_29_gram327_run0 := by decide +kernel

private theorem box27686_29_gram327_run : box27686_29_gram326_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_29_gram327_run0 :=
  box27686_29_gram327_run0_eq

def box27686_29_gram327 : Tree 12 := .close 1 0x3174
private theorem box27686_29_gram327_checked : box27686_29_gram327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram326_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram327_run (by decide +kernel)

private def box27686_29_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram326_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031))).map Grid.toRows)
private def box27686_29_gram328_run0 : Option (Grid 12) := box27686_29_gram328_run0Rows.map Grid.ofRows
private theorem box27686_29_gram328_run0_eq : (box27686_29_gram326_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031)) = box27686_29_gram328_run0 := by decide +kernel

private theorem box27686_29_gram328_run : box27686_29_gram326_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031) = box27686_29_gram328_run0 :=
  box27686_29_gram328_run0_eq

private def box27686_29_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram328_run0 0 0 1 10 (108078129635756) false).map Grid.toRows)
private def box27686_29_gram328_left : Option (Grid 12) := box27686_29_gram328_leftRows.map Grid.ofRows
private theorem box27686_29_gram328_left_eq : splitChild? row27686Orientation.signs box27686_29_gram328_run0 0 0 1 10 (108078129635756) false = box27686_29_gram328_left := by decide +kernel

private def box27686_29_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram328_run0 0 0 1 10 (108078129635756) true).map Grid.toRows)
private def box27686_29_gram328_right : Option (Grid 12) := box27686_29_gram328_rightRows.map Grid.ofRows
private theorem box27686_29_gram328_right_eq : splitChild? row27686Orientation.signs box27686_29_gram328_run0 0 0 1 10 (108078129635756) true = box27686_29_gram328_right := by decide +kernel

private def box27686_29_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram328_left.bind (run row27686Orientation.signs 9 0x217332102173213032108473217387a12130))).map Grid.toRows)
private def box27686_29_gram329_run0 : Option (Grid 12) := box27686_29_gram329_run0Rows.map Grid.ofRows
private theorem box27686_29_gram329_run0_eq : (box27686_29_gram328_left.bind (run row27686Orientation.signs 9 0x217332102173213032108473217387a12130)) = box27686_29_gram329_run0 := by decide +kernel

private theorem box27686_29_gram329_run : box27686_29_gram328_left.bind (run row27686Orientation.signs 9 0x217332102173213032108473217387a12130) = box27686_29_gram329_run0 :=
  box27686_29_gram329_run0_eq

private def box27686_29_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram329_run0 0 0 1 7 (-85577842500924) false).map Grid.toRows)
private def box27686_29_gram329_left : Option (Grid 12) := box27686_29_gram329_leftRows.map Grid.ofRows
private theorem box27686_29_gram329_left_eq : splitChild? row27686Orientation.signs box27686_29_gram329_run0 0 0 1 7 (-85577842500924) false = box27686_29_gram329_left := by decide +kernel

private def box27686_29_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram329_run0 0 0 1 7 (-85577842500924) true).map Grid.toRows)
private def box27686_29_gram329_right : Option (Grid 12) := box27686_29_gram329_rightRows.map Grid.ofRows
private theorem box27686_29_gram329_right_eq : splitChild? row27686Orientation.signs box27686_29_gram329_run0 0 0 1 7 (-85577842500924) true = box27686_29_gram329_right := by decide +kernel

private def box27686_29_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram329_left.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b732b78187413270b398b265709497839873b57387a1b781b398b198b794b19397839873817387a187419740b3988493987352738173537197414031327098409140981087a38073914387a175a184a1a4718471a37143717031))).map Grid.toRows)
private def box27686_29_gram330_run0 : Option (Grid 12) := box27686_29_gram330_run0Rows.map Grid.ofRows
private theorem box27686_29_gram330_run0_eq : (box27686_29_gram329_left.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b732b78187413270b398b265709497839873b57387a1b781b398b198b794b19397839873817387a187419740b3988493987352738173537197414031327098409140981087a38073914387a175a184a1a4718471a37143717031)) = box27686_29_gram330_run0 := by decide +kernel

private def box27686_29_gram330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram330_run0.bind (run row27686Orientation.signs 18 0xb265b573b2735273b753b732b78187413270b398b265709497839873b57387a1b781b398))).map Grid.toRows)
private def box27686_29_gram330_run32 : Option (Grid 12) := box27686_29_gram330_run32Rows.map Grid.ofRows
private theorem box27686_29_gram330_run32_eq : (box27686_29_gram330_run0.bind (run row27686Orientation.signs 18 0xb265b573b2735273b753b732b78187413270b398b265709497839873b57387a1b781b398)) = box27686_29_gram330_run32 := by decide +kernel

private theorem box27686_29_gram330_run : box27686_29_gram329_left.bind (run row27686Orientation.signs 50 0xb265b573b2735273b753b732b78187413270b398b265709497839873b57387a1b781b398b198b794b19397839873817387a187419740b3988493987352738173537197414031327098409140981087a38073914387a175a184a1a4718471a37143717031) = box27686_29_gram330_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xb265b573b2735273b753b732b78187413270b398b265709497839873b57387a1b781b398b198b794b19397839873817387a187419740b3988493987352738173537197414031327098409140981087a38073914387a175a184a1a4718471a37143717031 box27686_29_gram330_run0_eq (box27686_29_gram330_run32_eq)

def box27686_29_gram330 : Tree 12 := .close 50 0xb265b573b2735273b753b732b78187413270b398b265709497839873b57387a1b781b398b198b794b19397839873817387a187419740b3988493987352738173537197414031327098409140981087a38073914387a175a184a1a4718471a37143717031
private theorem box27686_29_gram330_checked : box27686_29_gram330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram329_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram330_run (by decide +kernel)

private def box27686_29_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram329_right.bind (run row27686Orientation.signs 32 0x98b696a586a5a693987385739562635287a1974187419140321086b996b892a390839873527381732173807387a1862196502130321086b996b861a590839873a2738273817321738073a6536352605287a196a184a195718741804186212130321061a5a6758273527381732173a6536352763287a184a19741874191402130321090a3527381732173635287a184a18741a9402130632032108493a9839783987352738173217350739543904360528471547153719741a041504197314031984091402130321087a380a3849352732173a073807398539543914375a184a154a18571a4718471a37153714371703121303210))).map Grid.toRows)
private def box27686_29_gram331_run0 : Option (Grid 12) := box27686_29_gram331_run0Rows.map Grid.ofRows
private theorem box27686_29_gram331_run0_eq : (box27686_29_gram329_right.bind (run row27686Orientation.signs 32 0x98b696a586a5a693987385739562635287a1974187419140321086b996b892a390839873527381732173807387a1862196502130321086b996b861a590839873a2738273817321738073a6536352605287a196a184a195718741804186212130321061a5a6758273527381732173a6536352763287a184a19741874191402130321090a3527381732173635287a184a18741a9402130632032108493a9839783987352738173217350739543904360528471547153719741a041504197314031984091402130321087a380a3849352732173a073807398539543914375a184a154a18571a4718471a37153714371703121303210)) = box27686_29_gram331_run0 := by decide +kernel

private def box27686_29_gram331_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram331_run0.bind (run row27686Orientation.signs 32 0x98b696a586a5a693987385739562635287a1974187419140321086b996b892a390839873527381732173807387a1862196502130321086b996b861a590839873a2738273817321738073a6536352605287a196a184a195718741804186212130321061a5a6758273527381732173a6536352763287a184a19741874191402130321090a3527381732173635287a184a18741a9402130632032108493a98397839873527381732173507395439043605284715471))).map Grid.toRows)
private def box27686_29_gram331_run32 : Option (Grid 12) := box27686_29_gram331_run32Rows.map Grid.ofRows
private theorem box27686_29_gram331_run32_eq : (box27686_29_gram331_run0.bind (run row27686Orientation.signs 32 0x98b696a586a5a693987385739562635287a1974187419140321086b996b892a390839873527381732173807387a1862196502130321086b996b861a590839873a2738273817321738073a6536352605287a196a184a195718741804186212130321061a5a6758273527381732173a6536352763287a184a19741874191402130321090a3527381732173635287a184a18741a9402130632032108493a98397839873527381732173507395439043605284715471)) = box27686_29_gram331_run32 := by decide +kernel

private def box27686_29_gram331_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram331_run32.bind (run row27686Orientation.signs 32 0x98b696a586a5a693987385739562635287a1974187419140321086b996b892a390839873527381732173807387a1862196502130321086b996b861a590839873a2738273817321738073a6536352605287a196a184a195718741804186212130321061a5a6758273527381732173a65363527632))).map Grid.toRows)
private def box27686_29_gram331_run64 : Option (Grid 12) := box27686_29_gram331_run64Rows.map Grid.ofRows
private theorem box27686_29_gram331_run64_eq : (box27686_29_gram331_run32.bind (run row27686Orientation.signs 32 0x98b696a586a5a693987385739562635287a1974187419140321086b996b892a390839873527381732173807387a1862196502130321086b996b861a590839873a2738273817321738073a6536352605287a196a184a195718741804186212130321061a5a6758273527381732173a65363527632)) = box27686_29_gram331_run64 := by decide +kernel

private def box27686_29_gram331_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram331_run64.bind (run row27686Orientation.signs 26 0x98b696a586a5a693987385739562635287a1974187419140321086b996b892a390839873527381732173807387a1862196502130))).map Grid.toRows)
private def box27686_29_gram331_run96 : Option (Grid 12) := box27686_29_gram331_run96Rows.map Grid.ofRows
private theorem box27686_29_gram331_run96_eq : (box27686_29_gram331_run64.bind (run row27686Orientation.signs 26 0x98b696a586a5a693987385739562635287a1974187419140321086b996b892a390839873527381732173807387a1862196502130)) = box27686_29_gram331_run96 := by decide +kernel

private theorem box27686_29_gram331_run : box27686_29_gram329_right.bind (run row27686Orientation.signs 122 0x98b696a586a5a693987385739562635287a1974187419140321086b996b892a390839873527381732173807387a1862196502130321086b996b861a590839873a2738273817321738073a6536352605287a196a184a195718741804186212130321061a5a6758273527381732173a6536352763287a184a19741874191402130321090a3527381732173635287a184a18741a9402130632032108493a9839783987352738173217350739543904360528471547153719741a041504197314031984091402130321087a380a3849352732173a073807398539543914375a184a154a18571a4718471a37153714371703121303210) = box27686_29_gram331_run96 :=
  run_from_eq row27686Orientation.signs 32 90 0x98b696a586a5a693987385739562635287a1974187419140321086b996b892a390839873527381732173807387a1862196502130321086b996b861a590839873a2738273817321738073a6536352605287a196a184a195718741804186212130321061a5a6758273527381732173a6536352763287a184a19741874191402130321090a3527381732173635287a184a18741a9402130632032108493a9839783987352738173217350739543904360528471547153719741a041504197314031984091402130321087a380a3849352732173a073807398539543914375a184a154a18571a4718471a37153714371703121303210 box27686_29_gram331_run0_eq (run_from_eq row27686Orientation.signs 32 58 0x98b696a586a5a693987385739562635287a1974187419140321086b996b892a390839873527381732173807387a1862196502130321086b996b861a590839873a2738273817321738073a6536352605287a196a184a195718741804186212130321061a5a6758273527381732173a6536352763287a184a19741874191402130321090a3527381732173635287a184a18741a9402130632032108493a98397839873527381732173507395439043605284715471 box27686_29_gram331_run32_eq (run_from_eq row27686Orientation.signs 32 26 0x98b696a586a5a693987385739562635287a1974187419140321086b996b892a390839873527381732173807387a1862196502130321086b996b861a590839873a2738273817321738073a6536352605287a196a184a195718741804186212130321061a5a6758273527381732173a65363527632 box27686_29_gram331_run64_eq (box27686_29_gram331_run96_eq)))

def box27686_29_gram331 : Tree 12 := .close 122 0x98b696a586a5a693987385739562635287a1974187419140321086b996b892a390839873527381732173807387a1862196502130321086b996b861a590839873a2738273817321738073a6536352605287a196a184a195718741804186212130321061a5a6758273527381732173a6536352763287a184a19741874191402130321090a3527381732173635287a184a18741a9402130632032108493a9839783987352738173217350739543904360528471547153719741a041504197314031984091402130321087a380a3849352732173a073807398539543914375a184a154a18571a4718471a37153714371703121303210
private theorem box27686_29_gram331_checked : box27686_29_gram331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram329_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram331_run (by decide +kernel)

def box27686_29_gram329 : Tree 12 := .split 9 0x217332102173213032108473217387a12130 1 7 (-85577842500924) box27686_29_gram330 box27686_29_gram331
private theorem box27686_29_gram329_checked : box27686_29_gram329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram328_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram329_run box27686_29_gram329_left_eq box27686_29_gram329_right_eq box27686_29_gram330_checked box27686_29_gram331_checked

private theorem box27686_29_gram332_run : box27686_29_gram328_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram328_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram328_right

private def box27686_29_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram328_right 0 0 1 7 (-85577842500924) false).map Grid.toRows)
private def box27686_29_gram332_left : Option (Grid 12) := box27686_29_gram332_leftRows.map Grid.ofRows
private theorem box27686_29_gram332_left_eq : splitChild? row27686Orientation.signs box27686_29_gram328_right 0 0 1 7 (-85577842500924) false = box27686_29_gram332_left := by decide +kernel

private def box27686_29_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram328_right 0 0 1 7 (-85577842500924) true).map Grid.toRows)
private def box27686_29_gram332_right : Option (Grid 12) := box27686_29_gram332_rightRows.map Grid.ofRows
private theorem box27686_29_gram332_right_eq : splitChild? row27686Orientation.signs box27686_29_gram328_right 0 0 1 7 (-85577842500924) true = box27686_29_gram332_right := by decide +kernel

private def box27686_29_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram332_left.bind (run row27686Orientation.signs 21 0x984097409043847153719741403187a380a38493a073807398539543914375a15471a371537143717031))).map Grid.toRows)
private def box27686_29_gram333_run0 : Option (Grid 12) := box27686_29_gram333_run0Rows.map Grid.ofRows
private theorem box27686_29_gram333_run0_eq : (box27686_29_gram332_left.bind (run row27686Orientation.signs 21 0x984097409043847153719741403187a380a38493a073807398539543914375a15471a371537143717031)) = box27686_29_gram333_run0 := by decide +kernel

private theorem box27686_29_gram333_run : box27686_29_gram332_left.bind (run row27686Orientation.signs 21 0x984097409043847153719741403187a380a38493a073807398539543914375a15471a371537143717031) = box27686_29_gram333_run0 :=
  box27686_29_gram333_run0_eq

private def box27686_29_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram333_run0 0 0 3 7 (-31478765812536) false).map Grid.toRows)
private def box27686_29_gram333_left : Option (Grid 12) := box27686_29_gram333_leftRows.map Grid.ofRows
private theorem box27686_29_gram333_left_eq : splitChild? row27686Orientation.signs box27686_29_gram333_run0 0 0 3 7 (-31478765812536) false = box27686_29_gram333_left := by decide +kernel

private def box27686_29_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram333_run0 0 0 3 7 (-31478765812536) true).map Grid.toRows)
private def box27686_29_gram333_right : Option (Grid 12) := box27686_29_gram333_rightRows.map Grid.ofRows
private theorem box27686_29_gram333_right_eq : splitChild? row27686Orientation.signs box27686_29_gram333_run0 0 0 3 7 (-31478765812536) true = box27686_29_gram333_right := by decide +kernel

private def box27686_29_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram333_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_29_gram334_run0 : Option (Grid 12) := box27686_29_gram334_run0Rows.map Grid.ofRows
private theorem box27686_29_gram334_run0_eq : (box27686_29_gram333_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_29_gram334_run0 := by decide +kernel

private theorem box27686_29_gram334_run : box27686_29_gram333_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_29_gram334_run0 :=
  box27686_29_gram334_run0_eq

def box27686_29_gram334 : Tree 12 := .close 1 0x3174
private theorem box27686_29_gram334_checked : box27686_29_gram334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram333_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram334_run (by decide +kernel)

private def box27686_29_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram333_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b352b732b790b098b785b265b065b084b093b4839083b573857380736052b78185718041b398b198b7948793b1939783987332709740b39887a384939873527381735073a37170313270))).map Grid.toRows)
private def box27686_29_gram335_run0 : Option (Grid 12) := box27686_29_gram335_run0Rows.map Grid.ofRows
private theorem box27686_29_gram335_run0_eq : (box27686_29_gram333_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b352b732b790b098b785b265b065b084b093b4839083b573857380736052b78185718041b398b198b7948793b1939783987332709740b39887a384939873527381735073a37170313270)) = box27686_29_gram335_run0 := by decide +kernel

private def box27686_29_gram335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram335_run0.bind (run row27686Orientation.signs 9 0xb265b573b273b753b352b732b790b098b785))).map Grid.toRows)
private def box27686_29_gram335_run32 : Option (Grid 12) := box27686_29_gram335_run32Rows.map Grid.ofRows
private theorem box27686_29_gram335_run32_eq : (box27686_29_gram335_run0.bind (run row27686Orientation.signs 9 0xb265b573b273b753b352b732b790b098b785)) = box27686_29_gram335_run32 := by decide +kernel

private theorem box27686_29_gram335_run : box27686_29_gram333_right.bind (run row27686Orientation.signs 41 0xb265b573b273b753b352b732b790b098b785b265b065b084b093b4839083b573857380736052b78185718041b398b198b7948793b1939783987332709740b39887a384939873527381735073a37170313270) = box27686_29_gram335_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb265b573b273b753b352b732b790b098b785b265b065b084b093b4839083b573857380736052b78185718041b398b198b7948793b1939783987332709740b39887a384939873527381735073a37170313270 box27686_29_gram335_run0_eq (box27686_29_gram335_run32_eq)

def box27686_29_gram335 : Tree 12 := .close 41 0xb265b573b273b753b352b732b790b098b785b265b065b084b093b4839083b573857380736052b78185718041b398b198b7948793b1939783987332709740b39887a384939873527381735073a37170313270
private theorem box27686_29_gram335_checked : box27686_29_gram335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram333_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram335_run (by decide +kernel)

def box27686_29_gram333 : Tree 12 := .split 21 0x984097409043847153719741403187a380a38493a073807398539543914375a15471a371537143717031 3 7 (-31478765812536) box27686_29_gram334 box27686_29_gram335
private theorem box27686_29_gram333_checked : box27686_29_gram333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram332_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram333_run box27686_29_gram333_left_eq box27686_29_gram333_right_eq box27686_29_gram334_checked box27686_29_gram335_checked

private def box27686_29_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram332_right.bind (run row27686Orientation.signs 32 0x61a5a6752173a65363527632213032102173635221303210849352732173321021735041a940213063203210a98321739853954360528571847154715371a041504140312130321087a38493527321739143a07287a175a154a1a471a371537143712130))).map Grid.toRows)
private def box27686_29_gram336_run0 : Option (Grid 12) := box27686_29_gram336_run0Rows.map Grid.ofRows
private theorem box27686_29_gram336_run0_eq : (box27686_29_gram332_right.bind (run row27686Orientation.signs 32 0x61a5a6752173a65363527632213032102173635221303210849352732173321021735041a940213063203210a98321739853954360528571847154715371a041504140312130321087a38493527321739143a07287a175a154a1a471a371537143712130)) = box27686_29_gram336_run0 := by decide +kernel

private def box27686_29_gram336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram336_run0.bind (run row27686Orientation.signs 18 0x61a5a6752173a65363527632213032102173635221303210849352732173321021735041))).map Grid.toRows)
private def box27686_29_gram336_run32 : Option (Grid 12) := box27686_29_gram336_run32Rows.map Grid.ofRows
private theorem box27686_29_gram336_run32_eq : (box27686_29_gram336_run0.bind (run row27686Orientation.signs 18 0x61a5a6752173a65363527632213032102173635221303210849352732173321021735041)) = box27686_29_gram336_run32 := by decide +kernel

private theorem box27686_29_gram336_run : box27686_29_gram332_right.bind (run row27686Orientation.signs 50 0x61a5a6752173a65363527632213032102173635221303210849352732173321021735041a940213063203210a98321739853954360528571847154715371a041504140312130321087a38493527321739143a07287a175a154a1a471a371537143712130) = box27686_29_gram336_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x61a5a6752173a65363527632213032102173635221303210849352732173321021735041a940213063203210a98321739853954360528571847154715371a041504140312130321087a38493527321739143a07287a175a154a1a471a371537143712130 box27686_29_gram336_run0_eq (box27686_29_gram336_run32_eq)

private def box27686_29_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram336_run32 0 0 3 7 (-31478765812536) false).map Grid.toRows)
private def box27686_29_gram336_left : Option (Grid 12) := box27686_29_gram336_leftRows.map Grid.ofRows
private theorem box27686_29_gram336_left_eq : splitChild? row27686Orientation.signs box27686_29_gram336_run32 0 0 3 7 (-31478765812536) false = box27686_29_gram336_left := by decide +kernel

private def box27686_29_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram336_run32 0 0 3 7 (-31478765812536) true).map Grid.toRows)
private def box27686_29_gram336_right : Option (Grid 12) := box27686_29_gram336_rightRows.map Grid.ofRows
private theorem box27686_29_gram336_right_eq : splitChild? row27686Orientation.signs box27686_29_gram336_run32 0 0 3 7 (-31478765812536) true = box27686_29_gram336_right := by decide +kernel

private def box27686_29_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram336_left.bind (run row27686Orientation.signs 32 0x86918621619086b996b898b6862186b996b861a5987396738273a653765360726352763286216321965097402130321086b961a596a3a98398739573827352732173a653607263526052703297419731a6216321a940984091402130321061a55273217380735073a653765395439043635284715371403163212130321087a375a3a27352732173a073914396a1a37153714371703121303210))).map Grid.toRows)
private def box27686_29_gram337_run0 : Option (Grid 12) := box27686_29_gram337_run0Rows.map Grid.ofRows
private theorem box27686_29_gram337_run0_eq : (box27686_29_gram336_left.bind (run row27686Orientation.signs 32 0x86918621619086b996b898b6862186b996b861a5987396738273a653765360726352763286216321965097402130321086b961a596a3a98398739573827352732173a653607263526052703297419731a6216321a940984091402130321061a55273217380735073a653765395439043635284715371403163212130321087a375a3a27352732173a073914396a1a37153714371703121303210)) = box27686_29_gram337_run0 := by decide +kernel

private def box27686_29_gram337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram337_run0.bind (run row27686Orientation.signs 32 0x86918621619086b996b898b6862186b996b861a5987396738273a653765360726352763286216321965097402130321086b961a596a3a98398739573827352732173a653607263526052703297419731a6216321a94098409140))).map Grid.toRows)
private def box27686_29_gram337_run32 : Option (Grid 12) := box27686_29_gram337_run32Rows.map Grid.ofRows
private theorem box27686_29_gram337_run32_eq : (box27686_29_gram337_run0.bind (run row27686Orientation.signs 32 0x86918621619086b996b898b6862186b996b861a5987396738273a653765360726352763286216321965097402130321086b961a596a3a98398739573827352732173a653607263526052703297419731a6216321a94098409140)) = box27686_29_gram337_run32 := by decide +kernel

private def box27686_29_gram337_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram337_run32.bind (run row27686Orientation.signs 13 0x86918621619086b996b898b6862186b996b861a5987396738273))).map Grid.toRows)
private def box27686_29_gram337_run64 : Option (Grid 12) := box27686_29_gram337_run64Rows.map Grid.ofRows
private theorem box27686_29_gram337_run64_eq : (box27686_29_gram337_run32.bind (run row27686Orientation.signs 13 0x86918621619086b996b898b6862186b996b861a5987396738273)) = box27686_29_gram337_run64 := by decide +kernel

private theorem box27686_29_gram337_run : box27686_29_gram336_left.bind (run row27686Orientation.signs 77 0x86918621619086b996b898b6862186b996b861a5987396738273a653765360726352763286216321965097402130321086b961a596a3a98398739573827352732173a653607263526052703297419731a6216321a940984091402130321061a55273217380735073a653765395439043635284715371403163212130321087a375a3a27352732173a073914396a1a37153714371703121303210) = box27686_29_gram337_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x86918621619086b996b898b6862186b996b861a5987396738273a653765360726352763286216321965097402130321086b961a596a3a98398739573827352732173a653607263526052703297419731a6216321a940984091402130321061a55273217380735073a653765395439043635284715371403163212130321087a375a3a27352732173a073914396a1a37153714371703121303210 box27686_29_gram337_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x86918621619086b996b898b6862186b996b861a5987396738273a653765360726352763286216321965097402130321086b961a596a3a98398739573827352732173a653607263526052703297419731a6216321a94098409140 box27686_29_gram337_run32_eq (box27686_29_gram337_run64_eq))

def box27686_29_gram337 : Tree 12 := .close 77 0x86918621619086b996b898b6862186b996b861a5987396738273a653765360726352763286216321965097402130321086b961a596a3a98398739573827352732173a653607263526052703297419731a6216321a940984091402130321061a55273217380735073a653765395439043635284715371403163212130321087a375a3a27352732173a073914396a1a37153714371703121303210
private theorem box27686_29_gram337_checked : box27686_29_gram337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram336_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram337_run (by decide +kernel)

private def box27686_29_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram336_right.bind (run row27686Orientation.signs 32 0xa9659574a693975395626352321096b886212130321086b961a596a392a382a3a9839873a2738273527381732173a6536352537197416321a9409840914021303210a67587a375a390a380a3a98352732173a073763296a1a371703121303210))).map Grid.toRows)
private def box27686_29_gram338_run0 : Option (Grid 12) := box27686_29_gram338_run0Rows.map Grid.ofRows
private theorem box27686_29_gram338_run0_eq : (box27686_29_gram336_right.bind (run row27686Orientation.signs 32 0xa9659574a693975395626352321096b886212130321086b961a596a392a382a3a9839873a2738273527381732173a6536352537197416321a9409840914021303210a67587a375a390a380a3a98352732173a073763296a1a371703121303210)) = box27686_29_gram338_run0 := by decide +kernel

private def box27686_29_gram338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram338_run0.bind (run row27686Orientation.signs 16 0xa9659574a693975395626352321096b886212130321086b961a596a392a382a3))).map Grid.toRows)
private def box27686_29_gram338_run32 : Option (Grid 12) := box27686_29_gram338_run32Rows.map Grid.ofRows
private theorem box27686_29_gram338_run32_eq : (box27686_29_gram338_run0.bind (run row27686Orientation.signs 16 0xa9659574a693975395626352321096b886212130321086b961a596a392a382a3)) = box27686_29_gram338_run32 := by decide +kernel

private theorem box27686_29_gram338_run : box27686_29_gram336_right.bind (run row27686Orientation.signs 48 0xa9659574a693975395626352321096b886212130321086b961a596a392a382a3a9839873a2738273527381732173a6536352537197416321a9409840914021303210a67587a375a390a380a3a98352732173a073763296a1a371703121303210) = box27686_29_gram338_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xa9659574a693975395626352321096b886212130321086b961a596a392a382a3a9839873a2738273527381732173a6536352537197416321a9409840914021303210a67587a375a390a380a3a98352732173a073763296a1a371703121303210 box27686_29_gram338_run0_eq (box27686_29_gram338_run32_eq)

def box27686_29_gram338 : Tree 12 := .close 48 0xa9659574a693975395626352321096b886212130321086b961a596a392a382a3a9839873a2738273527381732173a6536352537197416321a9409840914021303210a67587a375a390a380a3a98352732173a073763296a1a371703121303210
private theorem box27686_29_gram338_checked : box27686_29_gram338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram336_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram338_run (by decide +kernel)

def box27686_29_gram336 : Tree 12 := .split 50 0x61a5a6752173a65363527632213032102173635221303210849352732173321021735041a940213063203210a98321739853954360528571847154715371a041504140312130321087a38493527321739143a07287a175a154a1a471a371537143712130 3 7 (-31478765812536) box27686_29_gram337 box27686_29_gram338
private theorem box27686_29_gram336_checked : box27686_29_gram336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram332_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram336_run box27686_29_gram336_left_eq box27686_29_gram336_right_eq box27686_29_gram337_checked box27686_29_gram338_checked

def box27686_29_gram332 : Tree 12 := .split 0 0x0 1 7 (-85577842500924) box27686_29_gram333 box27686_29_gram336
private theorem box27686_29_gram332_checked : box27686_29_gram332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram328_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram332_run box27686_29_gram332_left_eq box27686_29_gram332_right_eq box27686_29_gram333_checked box27686_29_gram336_checked

def box27686_29_gram328 : Tree 12 := .split 4 0x327087a3a3717031 1 10 (108078129635756) box27686_29_gram329 box27686_29_gram332
private theorem box27686_29_gram328_checked : box27686_29_gram328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram326_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram328_run box27686_29_gram328_left_eq box27686_29_gram328_right_eq box27686_29_gram329_checked box27686_29_gram332_checked

def box27686_29_gram326 : Tree 12 := .split 6 0x923040313270957443719731 3 7 (-37352136240708) box27686_29_gram327 box27686_29_gram328
private theorem box27686_29_gram326_checked : box27686_29_gram326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram318_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram326_run box27686_29_gram326_left_eq box27686_29_gram326_right_eq box27686_29_gram327_checked box27686_29_gram328_checked

def box27686_29_gram318 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-96827986068340) box27686_29_gram319 box27686_29_gram326
private theorem box27686_29_gram318_checked : box27686_29_gram318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram310_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram318_run box27686_29_gram318_left_eq box27686_29_gram318_right_eq box27686_29_gram319_checked box27686_29_gram326_checked

def box27686_29_gram310 : Tree 12 := .split 0 0x0 1 10 (96827986068339) box27686_29_gram311 box27686_29_gram318
private theorem box27686_29_gram310_checked : box27686_29_gram310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram304_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram310_run box27686_29_gram310_left_eq box27686_29_gram310_right_eq box27686_29_gram311_checked box27686_29_gram318_checked

def box27686_29_gram304 : Tree 12 := .split 0 0x0 3 7 (-49098877097051) box27686_29_gram305 box27686_29_gram310
theorem box27686_29_gram304_checked : box27686_29_gram304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram292_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram304_run box27686_29_gram304_left_eq box27686_29_gram304_right_eq box27686_29_gram305_checked box27686_29_gram310_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
