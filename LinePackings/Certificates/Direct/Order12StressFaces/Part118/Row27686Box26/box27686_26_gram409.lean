module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_26_gram409_run : box27686_26_gram375_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram375_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram375_right

private def box27686_26_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram375_right 0 0 1 10 (95592158019744) false).map Grid.toRows)
private def box27686_26_gram409_left : Option (Grid 12) := box27686_26_gram409_leftRows.map Grid.ofRows
private theorem box27686_26_gram409_left_eq : splitChild? row27686Orientation.signs box27686_26_gram375_right 0 0 1 10 (95592158019744) false = box27686_26_gram409_left := by decide +kernel

private def box27686_26_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram375_right 0 0 1 10 (95592158019744) true).map Grid.toRows)
private def box27686_26_gram409_right : Option (Grid 12) := box27686_26_gram409_rightRows.map Grid.ofRows
private theorem box27686_26_gram409_right_eq : splitChild? row27686Orientation.signs box27686_26_gram375_right 0 0 1 10 (95592158019744) true = box27686_26_gram409_right := by decide +kernel

private theorem box27686_26_gram410_run : box27686_26_gram409_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram409_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram409_left

private def box27686_26_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram409_left 0 0 1 7 (-95592158019745) false).map Grid.toRows)
private def box27686_26_gram410_left : Option (Grid 12) := box27686_26_gram410_leftRows.map Grid.ofRows
private theorem box27686_26_gram410_left_eq : splitChild? row27686Orientation.signs box27686_26_gram409_left 0 0 1 7 (-95592158019745) false = box27686_26_gram410_left := by decide +kernel

private def box27686_26_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram409_left 0 0 1 7 (-95592158019745) true).map Grid.toRows)
private def box27686_26_gram410_right : Option (Grid 12) := box27686_26_gram410_rightRows.map Grid.ofRows
private theorem box27686_26_gram410_right_eq : splitChild? row27686Orientation.signs box27686_26_gram409_left 0 0 1 7 (-95592158019745) true = box27686_26_gram410_right := by decide +kernel

private def box27686_26_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram410_left.bind (run row27686Orientation.signs 26 0x981091749783807387a1809181909810917497839840983084a7807387a187a3a341403184934371437575a154a1a471a3717031))).map Grid.toRows)
private def box27686_26_gram411_run0 : Option (Grid 12) := box27686_26_gram411_run0Rows.map Grid.ofRows
private theorem box27686_26_gram411_run0_eq : (box27686_26_gram410_left.bind (run row27686Orientation.signs 26 0x981091749783807387a1809181909810917497839840983084a7807387a187a3a341403184934371437575a154a1a471a3717031)) = box27686_26_gram411_run0 := by decide +kernel

private theorem box27686_26_gram411_run : box27686_26_gram410_left.bind (run row27686Orientation.signs 26 0x981091749783807387a1809181909810917497839840983084a7807387a187a3a341403184934371437575a154a1a471a3717031) = box27686_26_gram411_run0 :=
  box27686_26_gram411_run0_eq

def box27686_26_gram411 : Tree 12 := .close 26 0x981091749783807387a1809181909810917497839840983084a7807387a187a3a341403184934371437575a154a1a471a3717031
private theorem box27686_26_gram411_checked : box27686_26_gram411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram410_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram411_run (by decide +kernel)

private def box27686_26_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram410_right.bind (run row27686Orientation.signs 32 0x91749783807387a180918130917497839173807387a180918130917497839173807387a18091813091749783807387a18091813091749783807387a180918130917497839173807387a18091917497839173817387a19783817387a1984098108173807387a184718473817387a18173914387a14371437587a375a154a1a471a3717031))).map Grid.toRows)
private def box27686_26_gram412_run0 : Option (Grid 12) := box27686_26_gram412_run0Rows.map Grid.ofRows
private theorem box27686_26_gram412_run0_eq : (box27686_26_gram410_right.bind (run row27686Orientation.signs 32 0x91749783807387a180918130917497839173807387a180918130917497839173807387a18091813091749783807387a18091813091749783807387a180918130917497839173807387a18091917497839173817387a19783817387a1984098108173807387a184718473817387a18173914387a14371437587a375a154a1a471a3717031)) = box27686_26_gram412_run0 := by decide +kernel

private def box27686_26_gram412_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram412_run0.bind (run row27686Orientation.signs 32 0x91749783807387a180918130917497839173807387a180918130917497839173807387a18091813091749783807387a18091813091749783807387a18091813091749783))).map Grid.toRows)
private def box27686_26_gram412_run32 : Option (Grid 12) := box27686_26_gram412_run32Rows.map Grid.ofRows
private theorem box27686_26_gram412_run32_eq : (box27686_26_gram412_run0.bind (run row27686Orientation.signs 32 0x91749783807387a180918130917497839173807387a180918130917497839173807387a18091813091749783807387a18091813091749783807387a18091813091749783)) = box27686_26_gram412_run32 := by decide +kernel

private def box27686_26_gram412_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram412_run32.bind (run row27686Orientation.signs 2 0x91749783))).map Grid.toRows)
private def box27686_26_gram412_run64 : Option (Grid 12) := box27686_26_gram412_run64Rows.map Grid.ofRows
private theorem box27686_26_gram412_run64_eq : (box27686_26_gram412_run32.bind (run row27686Orientation.signs 2 0x91749783)) = box27686_26_gram412_run64 := by decide +kernel

private theorem box27686_26_gram412_run : box27686_26_gram410_right.bind (run row27686Orientation.signs 66 0x91749783807387a180918130917497839173807387a180918130917497839173807387a18091813091749783807387a18091813091749783807387a180918130917497839173807387a18091917497839173817387a19783817387a1984098108173807387a184718473817387a18173914387a14371437587a375a154a1a471a3717031) = box27686_26_gram412_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x91749783807387a180918130917497839173807387a180918130917497839173807387a18091813091749783807387a18091813091749783807387a180918130917497839173807387a18091917497839173817387a19783817387a1984098108173807387a184718473817387a18173914387a14371437587a375a154a1a471a3717031 box27686_26_gram412_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x91749783807387a180918130917497839173807387a180918130917497839173807387a18091813091749783807387a18091813091749783807387a18091813091749783 box27686_26_gram412_run32_eq (box27686_26_gram412_run64_eq))

private def box27686_26_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram412_run64 0 0 3 7 (8315320747142) false).map Grid.toRows)
private def box27686_26_gram412_left : Option (Grid 12) := box27686_26_gram412_leftRows.map Grid.ofRows
private theorem box27686_26_gram412_left_eq : splitChild? row27686Orientation.signs box27686_26_gram412_run64 0 0 3 7 (8315320747142) false = box27686_26_gram412_left := by decide +kernel

private def box27686_26_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram412_run64 0 0 3 7 (8315320747142) true).map Grid.toRows)
private def box27686_26_gram412_right : Option (Grid 12) := box27686_26_gram412_rightRows.map Grid.ofRows
private theorem box27686_26_gram412_right_eq : splitChild? row27686Orientation.signs box27686_26_gram412_run64 0 0 3 7 (8315320747142) true = box27686_26_gram412_right := by decide +kernel

private def box27686_26_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram412_left.bind (run row27686Orientation.signs 30 0xa098a08390839873807387a18091a981a971a3719731703181909810719491749783908398739173807387a1a0918091a98197319031703181309810))).map Grid.toRows)
private def box27686_26_gram413_run0 : Option (Grid 12) := box27686_26_gram413_run0Rows.map Grid.ofRows
private theorem box27686_26_gram413_run0_eq : (box27686_26_gram412_left.bind (run row27686Orientation.signs 30 0xa098a08390839873807387a18091a981a971a3719731703181909810719491749783908398739173807387a1a0918091a98197319031703181309810)) = box27686_26_gram413_run0 := by decide +kernel

private theorem box27686_26_gram413_run : box27686_26_gram412_left.bind (run row27686Orientation.signs 30 0xa098a08390839873807387a18091a981a971a3719731703181909810719491749783908398739173807387a1a0918091a98197319031703181309810) = box27686_26_gram413_run0 :=
  box27686_26_gram413_run0_eq

def box27686_26_gram413 : Tree 12 := .close 30 0xa098a08390839873807387a18091a981a971a3719731703181909810719491749783908398739173807387a1a0918091a98197319031703181309810
private theorem box27686_26_gram413_checked : box27686_26_gram413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram412_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram413_run (by decide +kernel)

private def box27686_26_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram412_right.bind (run row27686Orientation.signs 14 0x80318190981081a77194917487939783908398739173807397317031))).map Grid.toRows)
private def box27686_26_gram414_run0 : Option (Grid 12) := box27686_26_gram414_run0Rows.map Grid.ofRows
private theorem box27686_26_gram414_run0_eq : (box27686_26_gram412_right.bind (run row27686Orientation.signs 14 0x80318190981081a77194917487939783908398739173807397317031)) = box27686_26_gram414_run0 := by decide +kernel

private theorem box27686_26_gram414_run : box27686_26_gram412_right.bind (run row27686Orientation.signs 14 0x80318190981081a77194917487939783908398739173807397317031) = box27686_26_gram414_run0 :=
  box27686_26_gram414_run0_eq

def box27686_26_gram414 : Tree 12 := .close 14 0x80318190981081a77194917487939783908398739173807397317031
private theorem box27686_26_gram414_checked : box27686_26_gram414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram412_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram414_run (by decide +kernel)

def box27686_26_gram412 : Tree 12 := .split 66 0x91749783807387a180918130917497839173807387a180918130917497839173807387a18091813091749783807387a18091813091749783807387a180918130917497839173807387a18091917497839173817387a19783817387a1984098108173807387a184718473817387a18173914387a14371437587a375a154a1a471a3717031 3 7 (8315320747142) box27686_26_gram413 box27686_26_gram414
private theorem box27686_26_gram412_checked : box27686_26_gram412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram410_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram412_run box27686_26_gram412_left_eq box27686_26_gram412_right_eq box27686_26_gram413_checked box27686_26_gram414_checked

def box27686_26_gram410 : Tree 12 := .split 0 0x0 1 7 (-95592158019745) box27686_26_gram411 box27686_26_gram412
private theorem box27686_26_gram410_checked : box27686_26_gram410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram409_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram410_run box27686_26_gram410_left_eq box27686_26_gram410_right_eq box27686_26_gram411_checked box27686_26_gram412_checked

private def box27686_26_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram409_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_26_gram415_run0 : Option (Grid 12) := box27686_26_gram415_run0Rows.map Grid.ofRows
private theorem box27686_26_gram415_run0_eq : (box27686_26_gram409_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_26_gram415_run0 := by decide +kernel

private theorem box27686_26_gram415_run : box27686_26_gram409_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_26_gram415_run0 :=
  box27686_26_gram415_run0_eq

private def box27686_26_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram415_run0 0 0 1 7 (-95592158019745) false).map Grid.toRows)
private def box27686_26_gram415_left : Option (Grid 12) := box27686_26_gram415_leftRows.map Grid.ofRows
private theorem box27686_26_gram415_left_eq : splitChild? row27686Orientation.signs box27686_26_gram415_run0 0 0 1 7 (-95592158019745) false = box27686_26_gram415_left := by decide +kernel

private def box27686_26_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram415_run0 0 0 1 7 (-95592158019745) true).map Grid.toRows)
private def box27686_26_gram415_right : Option (Grid 12) := box27686_26_gram415_rightRows.map Grid.ofRows
private theorem box27686_26_gram415_right_eq : splitChild? row27686Orientation.signs box27686_26_gram415_run0 0 0 1 7 (-95592158019745) true = box27686_26_gram415_right := by decide +kernel

private def box27686_26_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram415_left.bind (run row27686Orientation.signs 2 0xa941a471))).map Grid.toRows)
private def box27686_26_gram416_run0 : Option (Grid 12) := box27686_26_gram416_run0Rows.map Grid.ofRows
private theorem box27686_26_gram416_run0_eq : (box27686_26_gram415_left.bind (run row27686Orientation.signs 2 0xa941a471)) = box27686_26_gram416_run0 := by decide +kernel

private theorem box27686_26_gram416_run : box27686_26_gram415_left.bind (run row27686Orientation.signs 2 0xa941a471) = box27686_26_gram416_run0 :=
  box27686_26_gram416_run0_eq

private def box27686_26_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram416_run0 0 0 3 7 (8315320747142) false).map Grid.toRows)
private def box27686_26_gram416_left : Option (Grid 12) := box27686_26_gram416_leftRows.map Grid.ofRows
private theorem box27686_26_gram416_left_eq : splitChild? row27686Orientation.signs box27686_26_gram416_run0 0 0 3 7 (8315320747142) false = box27686_26_gram416_left := by decide +kernel

private def box27686_26_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram416_run0 0 0 3 7 (8315320747142) true).map Grid.toRows)
private def box27686_26_gram416_right : Option (Grid 12) := box27686_26_gram416_rightRows.map Grid.ofRows
private theorem box27686_26_gram416_right_eq : splitChild? row27686Orientation.signs box27686_26_gram416_run0 0 0 3 7 (8315320747142) true = box27686_26_gram416_right := by decide +kernel

private def box27686_26_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram416_left.bind (run row27686Orientation.signs 7 0x87a3a34140319143a37143717031))).map Grid.toRows)
private def box27686_26_gram417_run0 : Option (Grid 12) := box27686_26_gram417_run0Rows.map Grid.ofRows
private theorem box27686_26_gram417_run0_eq : (box27686_26_gram416_left.bind (run row27686Orientation.signs 7 0x87a3a34140319143a37143717031)) = box27686_26_gram417_run0 := by decide +kernel

private theorem box27686_26_gram417_run : box27686_26_gram416_left.bind (run row27686Orientation.signs 7 0x87a3a34140319143a37143717031) = box27686_26_gram417_run0 :=
  box27686_26_gram417_run0_eq

private def box27686_26_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram417_run0 0 0 1 10 (106910469005980) false).map Grid.toRows)
private def box27686_26_gram417_left : Option (Grid 12) := box27686_26_gram417_leftRows.map Grid.ofRows
private theorem box27686_26_gram417_left_eq : splitChild? row27686Orientation.signs box27686_26_gram417_run0 0 0 1 10 (106910469005980) false = box27686_26_gram417_left := by decide +kernel

private def box27686_26_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram417_run0 0 0 1 10 (106910469005980) true).map Grid.toRows)
private def box27686_26_gram417_right : Option (Grid 12) := box27686_26_gram417_rightRows.map Grid.ofRows
private theorem box27686_26_gram417_right_eq : splitChild? row27686Orientation.signs box27686_26_gram417_run0 0 0 1 10 (106910469005980) true = box27686_26_gram417_right := by decide +kernel

private def box27686_26_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram417_left.bind (run row27686Orientation.signs 12 0x807387a18091819091749783807387a198108173807387a1))).map Grid.toRows)
private def box27686_26_gram418_run0 : Option (Grid 12) := box27686_26_gram418_run0Rows.map Grid.ofRows
private theorem box27686_26_gram418_run0_eq : (box27686_26_gram417_left.bind (run row27686Orientation.signs 12 0x807387a18091819091749783807387a198108173807387a1)) = box27686_26_gram418_run0 := by decide +kernel

private theorem box27686_26_gram418_run : box27686_26_gram417_left.bind (run row27686Orientation.signs 12 0x807387a18091819091749783807387a198108173807387a1) = box27686_26_gram418_run0 :=
  box27686_26_gram418_run0_eq

def box27686_26_gram418 : Tree 12 := .close 12 0x807387a18091819091749783807387a198108173807387a1
private theorem box27686_26_gram418_checked : box27686_26_gram418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram417_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram418_run (by decide +kernel)

private def box27686_26_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram417_right.bind (run row27686Orientation.signs 26 0x9810917497839810917497839810917497839840849398408493981084a58573807387a15371a34187a385a175a154a1a471a341))).map Grid.toRows)
private def box27686_26_gram419_run0 : Option (Grid 12) := box27686_26_gram419_run0Rows.map Grid.ofRows
private theorem box27686_26_gram419_run0_eq : (box27686_26_gram417_right.bind (run row27686Orientation.signs 26 0x9810917497839810917497839810917497839840849398408493981084a58573807387a15371a34187a385a175a154a1a471a341)) = box27686_26_gram419_run0 := by decide +kernel

private theorem box27686_26_gram419_run : box27686_26_gram417_right.bind (run row27686Orientation.signs 26 0x9810917497839810917497839810917497839840849398408493981084a58573807387a15371a34187a385a175a154a1a471a341) = box27686_26_gram419_run0 :=
  box27686_26_gram419_run0_eq

private def box27686_26_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram419_run0 0 0 1 7 (-106910469005981) false).map Grid.toRows)
private def box27686_26_gram419_left : Option (Grid 12) := box27686_26_gram419_leftRows.map Grid.ofRows
private theorem box27686_26_gram419_left_eq : splitChild? row27686Orientation.signs box27686_26_gram419_run0 0 0 1 7 (-106910469005981) false = box27686_26_gram419_left := by decide +kernel

private def box27686_26_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram419_run0 0 0 1 7 (-106910469005981) true).map Grid.toRows)
private def box27686_26_gram419_right : Option (Grid 12) := box27686_26_gram419_rightRows.map Grid.ofRows
private theorem box27686_26_gram419_right_eq : splitChild? row27686Orientation.signs box27686_26_gram419_run0 0 0 1 7 (-106910469005981) true = box27686_26_gram419_right := by decide +kernel

private def box27686_26_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram419_left.bind (run row27686Orientation.signs 6 0xa094a983a073a471a3717031))).map Grid.toRows)
private def box27686_26_gram420_run0 : Option (Grid 12) := box27686_26_gram420_run0Rows.map Grid.ofRows
private theorem box27686_26_gram420_run0_eq : (box27686_26_gram419_left.bind (run row27686Orientation.signs 6 0xa094a983a073a471a3717031)) = box27686_26_gram420_run0 := by decide +kernel

private theorem box27686_26_gram420_run : box27686_26_gram419_left.bind (run row27686Orientation.signs 6 0xa094a983a073a471a3717031) = box27686_26_gram420_run0 :=
  box27686_26_gram420_run0_eq

def box27686_26_gram420 : Tree 12 := .close 6 0xa094a983a073a471a3717031
private theorem box27686_26_gram420_checked : box27686_26_gram420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram419_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram420_run (by decide +kernel)

private def box27686_26_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram419_right.bind (run row27686Orientation.signs 20 0xa084a073807380918471a3414031a490a94091a490a4a09487a38493a983a073a471a37143717031))).map Grid.toRows)
private def box27686_26_gram421_run0 : Option (Grid 12) := box27686_26_gram421_run0Rows.map Grid.ofRows
private theorem box27686_26_gram421_run0_eq : (box27686_26_gram419_right.bind (run row27686Orientation.signs 20 0xa084a073807380918471a3414031a490a94091a490a4a09487a38493a983a073a471a37143717031)) = box27686_26_gram421_run0 := by decide +kernel

private theorem box27686_26_gram421_run : box27686_26_gram419_right.bind (run row27686Orientation.signs 20 0xa084a073807380918471a3414031a490a94091a490a4a09487a38493a983a073a471a37143717031) = box27686_26_gram421_run0 :=
  box27686_26_gram421_run0_eq

def box27686_26_gram421 : Tree 12 := .close 20 0xa084a073807380918471a3414031a490a94091a490a4a09487a38493a983a073a471a37143717031
private theorem box27686_26_gram421_checked : box27686_26_gram421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram419_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram421_run (by decide +kernel)

def box27686_26_gram419 : Tree 12 := .split 26 0x9810917497839810917497839810917497839840849398408493981084a58573807387a15371a34187a385a175a154a1a471a341 1 7 (-106910469005981) box27686_26_gram420 box27686_26_gram421
private theorem box27686_26_gram419_checked : box27686_26_gram419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram417_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram419_run box27686_26_gram419_left_eq box27686_26_gram419_right_eq box27686_26_gram420_checked box27686_26_gram421_checked

def box27686_26_gram417 : Tree 12 := .split 7 0x87a3a34140319143a37143717031 1 10 (106910469005980) box27686_26_gram418 box27686_26_gram419
private theorem box27686_26_gram417_checked : box27686_26_gram417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram416_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram417_run box27686_26_gram417_left_eq box27686_26_gram417_right_eq box27686_26_gram418_checked box27686_26_gram419_checked

private def box27686_26_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram416_right.bind (run row27686Orientation.signs 4 0x4031914343717031))).map Grid.toRows)
private def box27686_26_gram422_run0 : Option (Grid 12) := box27686_26_gram422_run0Rows.map Grid.ofRows
private theorem box27686_26_gram422_run0_eq : (box27686_26_gram416_right.bind (run row27686Orientation.signs 4 0x4031914343717031)) = box27686_26_gram422_run0 := by decide +kernel

private theorem box27686_26_gram422_run : box27686_26_gram416_right.bind (run row27686Orientation.signs 4 0x4031914343717031) = box27686_26_gram422_run0 :=
  box27686_26_gram422_run0_eq

private def box27686_26_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram422_run0 0 0 1 10 (106910469005980) false).map Grid.toRows)
private def box27686_26_gram422_left : Option (Grid 12) := box27686_26_gram422_leftRows.map Grid.ofRows
private theorem box27686_26_gram422_left_eq : splitChild? row27686Orientation.signs box27686_26_gram422_run0 0 0 1 10 (106910469005980) false = box27686_26_gram422_left := by decide +kernel

private def box27686_26_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram422_run0 0 0 1 10 (106910469005980) true).map Grid.toRows)
private def box27686_26_gram422_right : Option (Grid 12) := box27686_26_gram422_rightRows.map Grid.ofRows
private theorem box27686_26_gram422_right_eq : splitChild? row27686Orientation.signs box27686_26_gram422_run0 0 0 1 10 (106910469005980) true = box27686_26_gram422_right := by decide +kernel

private def box27686_26_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram422_left.bind (run row27686Orientation.signs 18 0xa971973171949174a983978398a09180a9409810a983a073807387a1a34187a3a471a371))).map Grid.toRows)
private def box27686_26_gram423_run0 : Option (Grid 12) := box27686_26_gram423_run0Rows.map Grid.ofRows
private theorem box27686_26_gram423_run0_eq : (box27686_26_gram422_left.bind (run row27686Orientation.signs 18 0xa971973171949174a983978398a09180a9409810a983a073807387a1a34187a3a471a371)) = box27686_26_gram423_run0 := by decide +kernel

private theorem box27686_26_gram423_run : box27686_26_gram422_left.bind (run row27686Orientation.signs 18 0xa971973171949174a983978398a09180a9409810a983a073807387a1a34187a3a471a371) = box27686_26_gram423_run0 :=
  box27686_26_gram423_run0_eq

def box27686_26_gram423 : Tree 12 := .close 18 0xa971973171949174a983978398a09180a9409810a983a073807387a1a34187a3a471a371
private theorem box27686_26_gram423_checked : box27686_26_gram423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram422_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram423_run (by decide +kernel)

private def box27686_26_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram422_right.bind (run row27686Orientation.signs 28 0x807387a18091819091749783807387a181939873917397319174978398408493847184a098108473a073807387a1a05187a3507375a1a341))).map Grid.toRows)
private def box27686_26_gram424_run0 : Option (Grid 12) := box27686_26_gram424_run0Rows.map Grid.ofRows
private theorem box27686_26_gram424_run0_eq : (box27686_26_gram422_right.bind (run row27686Orientation.signs 28 0x807387a18091819091749783807387a181939873917397319174978398408493847184a098108473a073807387a1a05187a3507375a1a341)) = box27686_26_gram424_run0 := by decide +kernel

private theorem box27686_26_gram424_run : box27686_26_gram422_right.bind (run row27686Orientation.signs 28 0x807387a18091819091749783807387a181939873917397319174978398408493847184a098108473a073807387a1a05187a3507375a1a341) = box27686_26_gram424_run0 :=
  box27686_26_gram424_run0_eq

def box27686_26_gram424 : Tree 12 := .close 28 0x807387a18091819091749783807387a181939873917397319174978398408493847184a098108473a073807387a1a05187a3507375a1a341
private theorem box27686_26_gram424_checked : box27686_26_gram424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram422_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram424_run (by decide +kernel)

def box27686_26_gram422 : Tree 12 := .split 4 0x4031914343717031 1 10 (106910469005980) box27686_26_gram423 box27686_26_gram424
private theorem box27686_26_gram422_checked : box27686_26_gram422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram416_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram422_run box27686_26_gram422_left_eq box27686_26_gram422_right_eq box27686_26_gram423_checked box27686_26_gram424_checked

def box27686_26_gram416 : Tree 12 := .split 2 0xa941a471 3 7 (8315320747142) box27686_26_gram417 box27686_26_gram422
private theorem box27686_26_gram416_checked : box27686_26_gram416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram415_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram416_run box27686_26_gram416_left_eq box27686_26_gram416_right_eq box27686_26_gram417_checked box27686_26_gram422_checked

private def box27686_26_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram415_right.bind (run row27686Orientation.signs 3 0x9541437575a1))).map Grid.toRows)
private def box27686_26_gram425_run0 : Option (Grid 12) := box27686_26_gram425_run0Rows.map Grid.ofRows
private theorem box27686_26_gram425_run0_eq : (box27686_26_gram415_right.bind (run row27686Orientation.signs 3 0x9541437575a1)) = box27686_26_gram425_run0 := by decide +kernel

private theorem box27686_26_gram425_run : box27686_26_gram415_right.bind (run row27686Orientation.signs 3 0x9541437575a1) = box27686_26_gram425_run0 :=
  box27686_26_gram425_run0_eq

private def box27686_26_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram425_run0 0 0 3 7 (8315320747142) false).map Grid.toRows)
private def box27686_26_gram425_left : Option (Grid 12) := box27686_26_gram425_leftRows.map Grid.ofRows
private theorem box27686_26_gram425_left_eq : splitChild? row27686Orientation.signs box27686_26_gram425_run0 0 0 3 7 (8315320747142) false = box27686_26_gram425_left := by decide +kernel

private def box27686_26_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram425_run0 0 0 3 7 (8315320747142) true).map Grid.toRows)
private def box27686_26_gram425_right : Option (Grid 12) := box27686_26_gram425_rightRows.map Grid.ofRows
private theorem box27686_26_gram425_right_eq : splitChild? row27686Orientation.signs box27686_26_gram425_run0 0 0 3 7 (8315320747142) true = box27686_26_gram425_right := by decide +kernel

private def box27686_26_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram425_left.bind (run row27686Orientation.signs 6 0x327087a39143a37143717031))).map Grid.toRows)
private def box27686_26_gram426_run0 : Option (Grid 12) := box27686_26_gram426_run0Rows.map Grid.ofRows
private theorem box27686_26_gram426_run0_eq : (box27686_26_gram425_left.bind (run row27686Orientation.signs 6 0x327087a39143a37143717031)) = box27686_26_gram426_run0 := by decide +kernel

private theorem box27686_26_gram426_run : box27686_26_gram425_left.bind (run row27686Orientation.signs 6 0x327087a39143a37143717031) = box27686_26_gram426_run0 :=
  box27686_26_gram426_run0_eq

private def box27686_26_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram426_run0 0 0 1 10 (106910469005980) false).map Grid.toRows)
private def box27686_26_gram426_left : Option (Grid 12) := box27686_26_gram426_leftRows.map Grid.ofRows
private theorem box27686_26_gram426_left_eq : splitChild? row27686Orientation.signs box27686_26_gram426_run0 0 0 1 10 (106910469005980) false = box27686_26_gram426_left := by decide +kernel

private def box27686_26_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram426_run0 0 0 1 10 (106910469005980) true).map Grid.toRows)
private def box27686_26_gram426_right : Option (Grid 12) := box27686_26_gram426_rightRows.map Grid.ofRows
private theorem box27686_26_gram426_right_eq : splitChild? row27686Orientation.signs box27686_26_gram426_run0 0 0 1 10 (106910469005980) true = box27686_26_gram426_right := by decide +kernel

private def box27686_26_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram426_left.bind (run row27686Orientation.signs 32 0x7052753275a150a1a091a981a9717031327052b67194917497837083b573b2735273917381735073b75387a175a1b78153713270b398b198b7947194917487939783708398739173817387a175a180919731719491748793b19397839173817387a19731917487939783817387a187419731917484939783817387a184a1984098108173807387a184a184718473817387a1a471))).map Grid.toRows)
private def box27686_26_gram427_run0 : Option (Grid 12) := box27686_26_gram427_run0Rows.map Grid.ofRows
private theorem box27686_26_gram427_run0_eq : (box27686_26_gram426_left.bind (run row27686Orientation.signs 32 0x7052753275a150a1a091a981a9717031327052b67194917497837083b573b2735273917381735073b75387a175a1b78153713270b398b198b7947194917487939783708398739173817387a175a180919731719491748793b19397839173817387a19731917487939783817387a187419731917484939783817387a184a1984098108173807387a184a184718473817387a1a471)) = box27686_26_gram427_run0 := by decide +kernel

private def box27686_26_gram427_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram427_run0.bind (run row27686Orientation.signs 32 0x7052753275a150a1a091a981a9717031327052b67194917497837083b573b2735273917381735073b75387a175a1b78153713270b398b198b7947194917487939783708398739173817387a175a1809197317194))).map Grid.toRows)
private def box27686_26_gram427_run32 : Option (Grid 12) := box27686_26_gram427_run32Rows.map Grid.ofRows
private theorem box27686_26_gram427_run32_eq : (box27686_26_gram427_run0.bind (run row27686Orientation.signs 32 0x7052753275a150a1a091a981a9717031327052b67194917497837083b573b2735273917381735073b75387a175a1b78153713270b398b198b7947194917487939783708398739173817387a175a1809197317194)) = box27686_26_gram427_run32 := by decide +kernel

private def box27686_26_gram427_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram427_run32.bind (run row27686Orientation.signs 10 0x7052753275a150a1a091a981a9717031327052b6))).map Grid.toRows)
private def box27686_26_gram427_run64 : Option (Grid 12) := box27686_26_gram427_run64Rows.map Grid.ofRows
private theorem box27686_26_gram427_run64_eq : (box27686_26_gram427_run32.bind (run row27686Orientation.signs 10 0x7052753275a150a1a091a981a9717031327052b6)) = box27686_26_gram427_run64 := by decide +kernel

private theorem box27686_26_gram427_run : box27686_26_gram426_left.bind (run row27686Orientation.signs 74 0x7052753275a150a1a091a981a9717031327052b67194917497837083b573b2735273917381735073b75387a175a1b78153713270b398b198b7947194917487939783708398739173817387a175a180919731719491748793b19397839173817387a19731917487939783817387a187419731917484939783817387a184a1984098108173807387a184a184718473817387a1a471) = box27686_26_gram427_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x7052753275a150a1a091a981a9717031327052b67194917497837083b573b2735273917381735073b75387a175a1b78153713270b398b198b7947194917487939783708398739173817387a175a180919731719491748793b19397839173817387a19731917487939783817387a187419731917484939783817387a184a1984098108173807387a184a184718473817387a1a471 box27686_26_gram427_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x7052753275a150a1a091a981a9717031327052b67194917497837083b573b2735273917381735073b75387a175a1b78153713270b398b198b7947194917487939783708398739173817387a175a1809197317194 box27686_26_gram427_run32_eq (box27686_26_gram427_run64_eq))

def box27686_26_gram427 : Tree 12 := .close 74 0x7052753275a150a1a091a981a9717031327052b67194917497837083b573b2735273917381735073b75387a175a1b78153713270b398b198b7947194917487939783708398739173817387a175a180919731719491748793b19397839173817387a19731917487939783817387a187419731917484939783817387a184a1984098108173807387a184a184718473817387a1a471
private theorem box27686_26_gram427_checked : box27686_26_gram427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram426_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram427_run (by decide +kernel)

private theorem box27686_26_gram428_run : box27686_26_gram426_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram426_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram426_right

private def box27686_26_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram426_right 0 0 1 7 (-84273847033509) false).map Grid.toRows)
private def box27686_26_gram428_left : Option (Grid 12) := box27686_26_gram428_leftRows.map Grid.ofRows
private theorem box27686_26_gram428_left_eq : splitChild? row27686Orientation.signs box27686_26_gram426_right 0 0 1 7 (-84273847033509) false = box27686_26_gram428_left := by decide +kernel

private def box27686_26_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram426_right 0 0 1 7 (-84273847033509) true).map Grid.toRows)
private def box27686_26_gram428_right : Option (Grid 12) := box27686_26_gram428_rightRows.map Grid.ofRows
private theorem box27686_26_gram428_right_eq : splitChild? row27686Orientation.signs box27686_26_gram426_right 0 0 1 7 (-84273847033509) true = box27686_26_gram428_right := by decide +kernel

private def box27686_26_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram428_left.bind (run row27686Orientation.signs 32 0x21b6b1a561a5a695a67576b3b573b273b753ba81b781a9719571973163b8b398b198b7949174b193a98397839873b57395739173a653635287a1874197316320b39891748493b7839783987381736052874197315031917487a38493978352738173217384715371a3413270981084a587a380a38573a0738073914387a175a154a1a471a371537143717031))).map Grid.toRows)
private def box27686_26_gram429_run0 : Option (Grid 12) := box27686_26_gram429_run0Rows.map Grid.ofRows
private theorem box27686_26_gram429_run0_eq : (box27686_26_gram428_left.bind (run row27686Orientation.signs 32 0x21b6b1a561a5a695a67576b3b573b273b753ba81b781a9719571973163b8b398b198b7949174b193a98397839873b57395739173a653635287a1874197316320b39891748493b7839783987381736052874197315031917487a38493978352738173217384715371a3413270981084a587a380a38573a0738073914387a175a154a1a471a371537143717031)) = box27686_26_gram429_run0 := by decide +kernel

private def box27686_26_gram429_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram429_run0.bind (run row27686Orientation.signs 32 0x21b6b1a561a5a695a67576b3b573b273b753ba81b781a9719571973163b8b398b198b7949174b193a98397839873b57395739173a653635287a1874197316320b39891748493b78397839873))).map Grid.toRows)
private def box27686_26_gram429_run32 : Option (Grid 12) := box27686_26_gram429_run32Rows.map Grid.ofRows
private theorem box27686_26_gram429_run32_eq : (box27686_26_gram429_run0.bind (run row27686Orientation.signs 32 0x21b6b1a561a5a695a67576b3b573b273b753ba81b781a9719571973163b8b398b198b7949174b193a98397839873b57395739173a653635287a1874197316320b39891748493b78397839873)) = box27686_26_gram429_run32 := by decide +kernel

private def box27686_26_gram429_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram429_run32.bind (run row27686Orientation.signs 6 0x21b6b1a561a5a695a67576b3))).map Grid.toRows)
private def box27686_26_gram429_run64 : Option (Grid 12) := box27686_26_gram429_run64Rows.map Grid.ofRows
private theorem box27686_26_gram429_run64_eq : (box27686_26_gram429_run32.bind (run row27686Orientation.signs 6 0x21b6b1a561a5a695a67576b3)) = box27686_26_gram429_run64 := by decide +kernel

private theorem box27686_26_gram429_run : box27686_26_gram428_left.bind (run row27686Orientation.signs 70 0x21b6b1a561a5a695a67576b3b573b273b753ba81b781a9719571973163b8b398b198b7949174b193a98397839873b57395739173a653635287a1874197316320b39891748493b7839783987381736052874197315031917487a38493978352738173217384715371a3413270981084a587a380a38573a0738073914387a175a154a1a471a371537143717031) = box27686_26_gram429_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x21b6b1a561a5a695a67576b3b573b273b753ba81b781a9719571973163b8b398b198b7949174b193a98397839873b57395739173a653635287a1874197316320b39891748493b7839783987381736052874197315031917487a38493978352738173217384715371a3413270981084a587a380a38573a0738073914387a175a154a1a471a371537143717031 box27686_26_gram429_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x21b6b1a561a5a695a67576b3b573b273b753ba81b781a9719571973163b8b398b198b7949174b193a98397839873b57395739173a653635287a1874197316320b39891748493b78397839873 box27686_26_gram429_run32_eq (box27686_26_gram429_run64_eq))

def box27686_26_gram429 : Tree 12 := .close 70 0x21b6b1a561a5a695a67576b3b573b273b753ba81b781a9719571973163b8b398b198b7949174b193a98397839873b57395739173a653635287a1874197316320b39891748493b7839783987381736052874197315031917487a38493978352738173217384715371a3413270981084a587a380a38573a0738073914387a175a154a1a471a371537143717031
private theorem box27686_26_gram429_checked : box27686_26_gram429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram428_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram429_run (by decide +kernel)

private def box27686_26_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram428_right.bind (run row27686Orientation.signs 32 0xa691a6819681a961a6518621a6909840961086b961a960a996b861a5a685917490a3a6939783857382739173817380736352605287a18091967185718741973186219840321086b963b996b8b39861a5917498a3978382735273817321738073a6537653635287a196a184a1809187418621a940321086b996b861a5917498a390a3978382735273917381732173a653635287a196a184a187418621a9409840321061a5917490a38493a98397838273527381732173a653635287a184a184715031a9406320981032108493a9835273817321738073637260525371403132709810a67587a380a35273a073807350737653914387a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_26_gram430_run0 : Option (Grid 12) := box27686_26_gram430_run0Rows.map Grid.ofRows
private theorem box27686_26_gram430_run0_eq : (box27686_26_gram428_right.bind (run row27686Orientation.signs 32 0xa691a6819681a961a6518621a6909840961086b961a960a996b861a5a685917490a3a6939783857382739173817380736352605287a18091967185718741973186219840321086b963b996b8b39861a5917498a3978382735273817321738073a6537653635287a196a184a1809187418621a940321086b996b861a5917498a390a3978382735273917381732173a653635287a196a184a187418621a9409840321061a5917490a38493a98397838273527381732173a653635287a184a184715031a9406320981032108493a9835273817321738073637260525371403132709810a67587a380a35273a073807350737653914387a175a1a471a371537143717031)) = box27686_26_gram430_run0 := by decide +kernel

private def box27686_26_gram430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram430_run0.bind (run row27686Orientation.signs 32 0xa691a6819681a961a6518621a6909840961086b961a960a996b861a5a685917490a3a6939783857382739173817380736352605287a18091967185718741973186219840321086b963b996b8b39861a5917498a3978382735273817321738073a6537653635287a196a184a1809187418621a940321086b996b861a5917498a390a3978382735273917381732173a653635287a196a184a187418621a9409840321061a5917490a38493a98397838273527381732173a653635287a184a184715031))).map Grid.toRows)
private def box27686_26_gram430_run32 : Option (Grid 12) := box27686_26_gram430_run32Rows.map Grid.ofRows
private theorem box27686_26_gram430_run32_eq : (box27686_26_gram430_run0.bind (run row27686Orientation.signs 32 0xa691a6819681a961a6518621a6909840961086b961a960a996b861a5a685917490a3a6939783857382739173817380736352605287a18091967185718741973186219840321086b963b996b8b39861a5917498a3978382735273817321738073a6537653635287a196a184a1809187418621a940321086b996b861a5917498a390a3978382735273917381732173a653635287a196a184a187418621a9409840321061a5917490a38493a98397838273527381732173a653635287a184a184715031)) = box27686_26_gram430_run32 := by decide +kernel

private def box27686_26_gram430_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram430_run32.bind (run row27686Orientation.signs 32 0xa691a6819681a961a6518621a6909840961086b961a960a996b861a5a685917490a3a6939783857382739173817380736352605287a18091967185718741973186219840321086b963b996b8b39861a5917498a3978382735273817321738073a6537653635287a196a184a1809187418621a940321086b996b861a5917498a390a3))).map Grid.toRows)
private def box27686_26_gram430_run64 : Option (Grid 12) := box27686_26_gram430_run64Rows.map Grid.ofRows
private theorem box27686_26_gram430_run64_eq : (box27686_26_gram430_run32.bind (run row27686Orientation.signs 32 0xa691a6819681a961a6518621a6909840961086b961a960a996b861a5a685917490a3a6939783857382739173817380736352605287a18091967185718741973186219840321086b963b996b8b39861a5917498a3978382735273817321738073a6537653635287a196a184a1809187418621a940321086b996b861a5917498a390a3)) = box27686_26_gram430_run64 := by decide +kernel

private def box27686_26_gram430_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram430_run64.bind (run row27686Orientation.signs 32 0xa691a6819681a961a6518621a6909840961086b961a960a996b861a5a685917490a3a6939783857382739173817380736352605287a1809196718571874197318621))).map Grid.toRows)
private def box27686_26_gram430_run96 : Option (Grid 12) := box27686_26_gram430_run96Rows.map Grid.ofRows
private theorem box27686_26_gram430_run96_eq : (box27686_26_gram430_run64.bind (run row27686Orientation.signs 32 0xa691a6819681a961a6518621a6909840961086b961a960a996b861a5a685917490a3a6939783857382739173817380736352605287a1809196718571874197318621)) = box27686_26_gram430_run96 := by decide +kernel

private def box27686_26_gram430_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram430_run96.bind (run row27686Orientation.signs 1 0xa691))).map Grid.toRows)
private def box27686_26_gram430_run128 : Option (Grid 12) := box27686_26_gram430_run128Rows.map Grid.ofRows
private theorem box27686_26_gram430_run128_eq : (box27686_26_gram430_run96.bind (run row27686Orientation.signs 1 0xa691)) = box27686_26_gram430_run128 := by decide +kernel

private theorem box27686_26_gram430_run : box27686_26_gram428_right.bind (run row27686Orientation.signs 129 0xa691a6819681a961a6518621a6909840961086b961a960a996b861a5a685917490a3a6939783857382739173817380736352605287a18091967185718741973186219840321086b963b996b8b39861a5917498a3978382735273817321738073a6537653635287a196a184a1809187418621a940321086b996b861a5917498a390a3978382735273917381732173a653635287a196a184a187418621a9409840321061a5917490a38493a98397838273527381732173a653635287a184a184715031a9406320981032108493a9835273817321738073637260525371403132709810a67587a380a35273a073807350737653914387a175a1a471a371537143717031) = box27686_26_gram430_run128 :=
  run_from_eq row27686Orientation.signs 32 97 0xa691a6819681a961a6518621a6909840961086b961a960a996b861a5a685917490a3a6939783857382739173817380736352605287a18091967185718741973186219840321086b963b996b8b39861a5917498a3978382735273817321738073a6537653635287a196a184a1809187418621a940321086b996b861a5917498a390a3978382735273917381732173a653635287a196a184a187418621a9409840321061a5917490a38493a98397838273527381732173a653635287a184a184715031a9406320981032108493a9835273817321738073637260525371403132709810a67587a380a35273a073807350737653914387a175a1a471a371537143717031 box27686_26_gram430_run0_eq (run_from_eq row27686Orientation.signs 32 65 0xa691a6819681a961a6518621a6909840961086b961a960a996b861a5a685917490a3a6939783857382739173817380736352605287a18091967185718741973186219840321086b963b996b8b39861a5917498a3978382735273817321738073a6537653635287a196a184a1809187418621a940321086b996b861a5917498a390a3978382735273917381732173a653635287a196a184a187418621a9409840321061a5917490a38493a98397838273527381732173a653635287a184a184715031 box27686_26_gram430_run32_eq (run_from_eq row27686Orientation.signs 32 33 0xa691a6819681a961a6518621a6909840961086b961a960a996b861a5a685917490a3a6939783857382739173817380736352605287a18091967185718741973186219840321086b963b996b8b39861a5917498a3978382735273817321738073a6537653635287a196a184a1809187418621a940321086b996b861a5917498a390a3 box27686_26_gram430_run64_eq (run_from_eq row27686Orientation.signs 32 1 0xa691a6819681a961a6518621a6909840961086b961a960a996b861a5a685917490a3a6939783857382739173817380736352605287a1809196718571874197318621 box27686_26_gram430_run96_eq (box27686_26_gram430_run128_eq))))

def box27686_26_gram430 : Tree 12 := .close 129 0xa691a6819681a961a6518621a6909840961086b961a960a996b861a5a685917490a3a6939783857382739173817380736352605287a18091967185718741973186219840321086b963b996b8b39861a5917498a3978382735273817321738073a6537653635287a196a184a1809187418621a940321086b996b861a5917498a390a3978382735273917381732173a653635287a196a184a187418621a9409840321061a5917490a38493a98397838273527381732173a653635287a184a184715031a9406320981032108493a9835273817321738073637260525371403132709810a67587a380a35273a073807350737653914387a175a1a471a371537143717031
private theorem box27686_26_gram430_checked : box27686_26_gram430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram428_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram430_run (by decide +kernel)

def box27686_26_gram428 : Tree 12 := .split 0 0x0 1 7 (-84273847033509) box27686_26_gram429 box27686_26_gram430
private theorem box27686_26_gram428_checked : box27686_26_gram428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram426_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram428_run box27686_26_gram428_left_eq box27686_26_gram428_right_eq box27686_26_gram429_checked box27686_26_gram430_checked

def box27686_26_gram426 : Tree 12 := .split 6 0x327087a39143a37143717031 1 10 (106910469005980) box27686_26_gram427 box27686_26_gram428
private theorem box27686_26_gram426_checked : box27686_26_gram426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram425_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram426_run box27686_26_gram426_left_eq box27686_26_gram426_right_eq box27686_26_gram427_checked box27686_26_gram428_checked

private def box27686_26_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram425_right.bind (run row27686Orientation.signs 8 0x4031923087a39143a371437170313270))).map Grid.toRows)
private def box27686_26_gram431_run0 : Option (Grid 12) := box27686_26_gram431_run0Rows.map Grid.ofRows
private theorem box27686_26_gram431_run0_eq : (box27686_26_gram425_right.bind (run row27686Orientation.signs 8 0x4031923087a39143a371437170313270)) = box27686_26_gram431_run0 := by decide +kernel

private theorem box27686_26_gram431_run : box27686_26_gram425_right.bind (run row27686Orientation.signs 8 0x4031923087a39143a371437170313270) = box27686_26_gram431_run0 :=
  box27686_26_gram431_run0_eq

private def box27686_26_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram431_run0 0 0 1 10 (106910469005980) false).map Grid.toRows)
private def box27686_26_gram431_left : Option (Grid 12) := box27686_26_gram431_leftRows.map Grid.ofRows
private theorem box27686_26_gram431_left_eq : splitChild? row27686Orientation.signs box27686_26_gram431_run0 0 0 1 10 (106910469005980) false = box27686_26_gram431_left := by decide +kernel

private def box27686_26_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram431_run0 0 0 1 10 (106910469005980) true).map Grid.toRows)
private def box27686_26_gram431_right : Option (Grid 12) := box27686_26_gram431_rightRows.map Grid.ofRows
private theorem box27686_26_gram431_right_eq : splitChild? row27686Orientation.signs box27686_26_gram431_run0 0 0 1 10 (106910469005980) true = box27686_26_gram431_right := by decide +kernel

private def box27686_26_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram431_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b75375a1b781537187418490819032709810b398b198b79471949174b193819397839873807387a1973190319174819397839873917387a1973191749783817387a1984084a584938173807387a185a1981085738173807387a175a154a1a471))).map Grid.toRows)
private def box27686_26_gram432_run0 : Option (Grid 12) := box27686_26_gram432_run0Rows.map Grid.ofRows
private theorem box27686_26_gram432_run0_eq : (box27686_26_gram431_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b75375a1b781537187418490819032709810b398b198b79471949174b193819397839873807387a1973190319174819397839873917387a1973191749783817387a1984084a584938173807387a185a1981085738173807387a175a154a1a471)) = box27686_26_gram432_run0 := by decide +kernel

private def box27686_26_gram432_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram432_run0.bind (run row27686Orientation.signs 21 0x52b6b265b573b2735273b75375a1b781537187418490819032709810b398b198b79471949174b1938193))).map Grid.toRows)
private def box27686_26_gram432_run32 : Option (Grid 12) := box27686_26_gram432_run32Rows.map Grid.ofRows
private theorem box27686_26_gram432_run32_eq : (box27686_26_gram432_run0.bind (run row27686Orientation.signs 21 0x52b6b265b573b2735273b75375a1b781537187418490819032709810b398b198b79471949174b1938193)) = box27686_26_gram432_run32 := by decide +kernel

private theorem box27686_26_gram432_run : box27686_26_gram431_left.bind (run row27686Orientation.signs 53 0x52b6b265b573b2735273b75375a1b781537187418490819032709810b398b198b79471949174b193819397839873807387a1973190319174819397839873917387a1973191749783817387a1984084a584938173807387a185a1981085738173807387a175a154a1a471) = box27686_26_gram432_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x52b6b265b573b2735273b75375a1b781537187418490819032709810b398b198b79471949174b193819397839873807387a1973190319174819397839873917387a1973191749783817387a1984084a584938173807387a185a1981085738173807387a175a154a1a471 box27686_26_gram432_run0_eq (box27686_26_gram432_run32_eq)

def box27686_26_gram432 : Tree 12 := .close 53 0x52b6b265b573b2735273b75375a1b781537187418490819032709810b398b198b79471949174b193819397839873807387a1973190319174819397839873917387a1973191749783817387a1984084a584938173807387a185a1981085738173807387a175a154a1a471
private theorem box27686_26_gram432_checked : box27686_26_gram432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram431_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram432_run (by decide +kernel)

private def box27686_26_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram431_right.bind (run row27686Orientation.signs 7 0x857387a35371a34185a175a1a471))).map Grid.toRows)
private def box27686_26_gram433_run0 : Option (Grid 12) := box27686_26_gram433_run0Rows.map Grid.ofRows
private theorem box27686_26_gram433_run0_eq : (box27686_26_gram431_right.bind (run row27686Orientation.signs 7 0x857387a35371a34185a175a1a471)) = box27686_26_gram433_run0 := by decide +kernel

private theorem box27686_26_gram433_run : box27686_26_gram431_right.bind (run row27686Orientation.signs 7 0x857387a35371a34185a175a1a471) = box27686_26_gram433_run0 :=
  box27686_26_gram433_run0_eq

private def box27686_26_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram433_run0 0 0 1 7 (-84273847033509) false).map Grid.toRows)
private def box27686_26_gram433_left : Option (Grid 12) := box27686_26_gram433_leftRows.map Grid.ofRows
private theorem box27686_26_gram433_left_eq : splitChild? row27686Orientation.signs box27686_26_gram433_run0 0 0 1 7 (-84273847033509) false = box27686_26_gram433_left := by decide +kernel

private def box27686_26_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram433_run0 0 0 1 7 (-84273847033509) true).map Grid.toRows)
private def box27686_26_gram433_right : Option (Grid 12) := box27686_26_gram433_rightRows.map Grid.ofRows
private theorem box27686_26_gram433_right_eq : splitChild? row27686Orientation.signs box27686_26_gram433_run0 0 0 1 7 (-84273847033509) true = box27686_26_gram433_right := by decide +kernel

private def box27686_26_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram433_left.bind (run row27686Orientation.signs 32 0x40a8a09880a4a094a98390839873a0738073809184717051a3419731a490a940a09491748493a98397834031981087a3a07380735073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_26_gram434_run0 : Option (Grid 12) := box27686_26_gram434_run0Rows.map Grid.ofRows
private theorem box27686_26_gram434_run0_eq : (box27686_26_gram433_left.bind (run row27686Orientation.signs 32 0x40a8a09880a4a094a98390839873a0738073809184717051a3419731a490a940a09491748493a98397834031981087a3a07380735073914375a1a471a37143717031)) = box27686_26_gram434_run0 := by decide +kernel

private def box27686_26_gram434_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram434_run0.bind (run row27686Orientation.signs 1 0x40a8))).map Grid.toRows)
private def box27686_26_gram434_run32 : Option (Grid 12) := box27686_26_gram434_run32Rows.map Grid.ofRows
private theorem box27686_26_gram434_run32_eq : (box27686_26_gram434_run0.bind (run row27686Orientation.signs 1 0x40a8)) = box27686_26_gram434_run32 := by decide +kernel

private theorem box27686_26_gram434_run : box27686_26_gram433_left.bind (run row27686Orientation.signs 33 0x40a8a09880a4a094a98390839873a0738073809184717051a3419731a490a940a09491748493a98397834031981087a3a07380735073914375a1a471a37143717031) = box27686_26_gram434_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x40a8a09880a4a094a98390839873a0738073809184717051a3419731a490a940a09491748493a98397834031981087a3a07380735073914375a1a471a37143717031 box27686_26_gram434_run0_eq (box27686_26_gram434_run32_eq)

def box27686_26_gram434 : Tree 12 := .close 33 0x40a8a09880a4a094a98390839873a0738073809184717051a3419731a490a940a09491748493a98397834031981087a3a07380735073914375a1a471a37143717031
private theorem box27686_26_gram434_checked : box27686_26_gram434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram433_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram434_run (by decide +kernel)

private def box27686_26_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram433_right.bind (run row27686Orientation.signs 32 0x719696a561a5a695a96595749174a693978391737692956287a196719731a94063b996b8b398917498a392a390a39783817387a18621a94061a582738173a6537653635287a18741632090a38493a9838173605284718741a940984087a38493a983a273527381732173a073847154715371a341503140313270984084a5a67587a38493857380739853954387a175a154a1a471a371537143717031))).map Grid.toRows)
private def box27686_26_gram435_run0 : Option (Grid 12) := box27686_26_gram435_run0Rows.map Grid.ofRows
private theorem box27686_26_gram435_run0_eq : (box27686_26_gram433_right.bind (run row27686Orientation.signs 32 0x719696a561a5a695a96595749174a693978391737692956287a196719731a94063b996b8b398917498a392a390a39783817387a18621a94061a582738173a6537653635287a18741632090a38493a9838173605284718741a940984087a38493a983a273527381732173a073847154715371a341503140313270984084a5a67587a38493857380739853954387a175a154a1a471a371537143717031)) = box27686_26_gram435_run0 := by decide +kernel

private def box27686_26_gram435_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram435_run0.bind (run row27686Orientation.signs 32 0x719696a561a5a695a96595749174a693978391737692956287a196719731a94063b996b8b398917498a392a390a39783817387a18621a94061a582738173a6537653635287a18741632090a38493a9838173605284718741a9409840))).map Grid.toRows)
private def box27686_26_gram435_run32 : Option (Grid 12) := box27686_26_gram435_run32Rows.map Grid.ofRows
private theorem box27686_26_gram435_run32_eq : (box27686_26_gram435_run0.bind (run row27686Orientation.signs 32 0x719696a561a5a695a96595749174a693978391737692956287a196719731a94063b996b8b398917498a392a390a39783817387a18621a94061a582738173a6537653635287a18741632090a38493a9838173605284718741a9409840)) = box27686_26_gram435_run32 := by decide +kernel

private def box27686_26_gram435_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram435_run32.bind (run row27686Orientation.signs 14 0x719696a561a5a695a96595749174a693978391737692956287a19671))).map Grid.toRows)
private def box27686_26_gram435_run64 : Option (Grid 12) := box27686_26_gram435_run64Rows.map Grid.ofRows
private theorem box27686_26_gram435_run64_eq : (box27686_26_gram435_run32.bind (run row27686Orientation.signs 14 0x719696a561a5a695a96595749174a693978391737692956287a19671)) = box27686_26_gram435_run64 := by decide +kernel

private theorem box27686_26_gram435_run : box27686_26_gram433_right.bind (run row27686Orientation.signs 78 0x719696a561a5a695a96595749174a693978391737692956287a196719731a94063b996b8b398917498a392a390a39783817387a18621a94061a582738173a6537653635287a18741632090a38493a9838173605284718741a940984087a38493a983a273527381732173a073847154715371a341503140313270984084a5a67587a38493857380739853954387a175a154a1a471a371537143717031) = box27686_26_gram435_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x719696a561a5a695a96595749174a693978391737692956287a196719731a94063b996b8b398917498a392a390a39783817387a18621a94061a582738173a6537653635287a18741632090a38493a9838173605284718741a940984087a38493a983a273527381732173a073847154715371a341503140313270984084a5a67587a38493857380739853954387a175a154a1a471a371537143717031 box27686_26_gram435_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x719696a561a5a695a96595749174a693978391737692956287a196719731a94063b996b8b398917498a392a390a39783817387a18621a94061a582738173a6537653635287a18741632090a38493a9838173605284718741a9409840 box27686_26_gram435_run32_eq (box27686_26_gram435_run64_eq))

def box27686_26_gram435 : Tree 12 := .close 78 0x719696a561a5a695a96595749174a693978391737692956287a196719731a94063b996b8b398917498a392a390a39783817387a18621a94061a582738173a6537653635287a18741632090a38493a9838173605284718741a940984087a38493a983a273527381732173a073847154715371a341503140313270984084a5a67587a38493857380739853954387a175a154a1a471a371537143717031
private theorem box27686_26_gram435_checked : box27686_26_gram435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram433_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram435_run (by decide +kernel)

def box27686_26_gram433 : Tree 12 := .split 7 0x857387a35371a34185a175a1a471 1 7 (-84273847033509) box27686_26_gram434 box27686_26_gram435
private theorem box27686_26_gram433_checked : box27686_26_gram433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram431_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram433_run box27686_26_gram433_left_eq box27686_26_gram433_right_eq box27686_26_gram434_checked box27686_26_gram435_checked

def box27686_26_gram431 : Tree 12 := .split 8 0x4031923087a39143a371437170313270 1 10 (106910469005980) box27686_26_gram432 box27686_26_gram433
private theorem box27686_26_gram431_checked : box27686_26_gram431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram425_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram431_run box27686_26_gram431_left_eq box27686_26_gram431_right_eq box27686_26_gram432_checked box27686_26_gram433_checked

def box27686_26_gram425 : Tree 12 := .split 3 0x9541437575a1 3 7 (8315320747142) box27686_26_gram426 box27686_26_gram431
private theorem box27686_26_gram425_checked : box27686_26_gram425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram415_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram425_run box27686_26_gram425_left_eq box27686_26_gram425_right_eq box27686_26_gram426_checked box27686_26_gram431_checked

def box27686_26_gram415 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-95592158019745) box27686_26_gram416 box27686_26_gram425
private theorem box27686_26_gram415_checked : box27686_26_gram415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram409_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram415_run box27686_26_gram415_left_eq box27686_26_gram415_right_eq box27686_26_gram416_checked box27686_26_gram425_checked

def box27686_26_gram409 : Tree 12 := .split 0 0x0 1 10 (95592158019744) box27686_26_gram410 box27686_26_gram415
theorem box27686_26_gram409_checked : box27686_26_gram409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram375_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram409_run box27686_26_gram409_left_eq box27686_26_gram409_right_eq box27686_26_gram410_checked box27686_26_gram415_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
