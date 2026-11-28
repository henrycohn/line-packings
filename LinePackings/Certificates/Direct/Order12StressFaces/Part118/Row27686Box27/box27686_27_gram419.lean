module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_27_gram419_run : box27686_27_gram385_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram385_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram385_right

private def box27686_27_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram385_right 0 0 1 7 (-96003797649718) false).map Grid.toRows)
private def box27686_27_gram419_left : Option (Grid 12) := box27686_27_gram419_leftRows.map Grid.ofRows
private theorem box27686_27_gram419_left_eq : splitChild? row27686Orientation.signs box27686_27_gram385_right 0 0 1 7 (-96003797649718) false = box27686_27_gram419_left := by decide +kernel

private def box27686_27_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram385_right 0 0 1 7 (-96003797649718) true).map Grid.toRows)
private def box27686_27_gram419_right : Option (Grid 12) := box27686_27_gram419_rightRows.map Grid.ofRows
private theorem box27686_27_gram419_right_eq : splitChild? row27686Orientation.signs box27686_27_gram385_right 0 0 1 7 (-96003797649718) true = box27686_27_gram419_right := by decide +kernel

private def box27686_27_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram419_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_27_gram420_run0 : Option (Grid 12) := box27686_27_gram420_run0Rows.map Grid.ofRows
private theorem box27686_27_gram420_run0_eq : (box27686_27_gram419_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_27_gram420_run0 := by decide +kernel

private theorem box27686_27_gram420_run : box27686_27_gram419_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_27_gram420_run0 :=
  box27686_27_gram420_run0_eq

private def box27686_27_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram420_run0 0 0 1 10 (96003797649717) false).map Grid.toRows)
private def box27686_27_gram420_left : Option (Grid 12) := box27686_27_gram420_leftRows.map Grid.ofRows
private theorem box27686_27_gram420_left_eq : splitChild? row27686Orientation.signs box27686_27_gram420_run0 0 0 1 10 (96003797649717) false = box27686_27_gram420_left := by decide +kernel

private def box27686_27_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram420_run0 0 0 1 10 (96003797649717) true).map Grid.toRows)
private def box27686_27_gram420_right : Option (Grid 12) := box27686_27_gram420_rightRows.map Grid.ofRows
private theorem box27686_27_gram420_right_eq : splitChild? row27686Orientation.signs box27686_27_gram420_run0 0 0 1 10 (96003797649717) true = box27686_27_gram420_right := by decide +kernel

private def box27686_27_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram420_left.bind (run row27686Orientation.signs 31 0xa981a971a94197318190981071949174978390839173809191809810917497839840983084a7807387a187a3a341403184934371437575a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram421_run0 : Option (Grid 12) := box27686_27_gram421_run0Rows.map Grid.ofRows
private theorem box27686_27_gram421_run0_eq : (box27686_27_gram420_left.bind (run row27686Orientation.signs 31 0xa981a971a94197318190981071949174978390839173809191809810917497839840983084a7807387a187a3a341403184934371437575a154a1a471a371)) = box27686_27_gram421_run0 := by decide +kernel

private theorem box27686_27_gram421_run : box27686_27_gram420_left.bind (run row27686Orientation.signs 31 0xa981a971a94197318190981071949174978390839173809191809810917497839840983084a7807387a187a3a341403184934371437575a154a1a471a371) = box27686_27_gram421_run0 :=
  box27686_27_gram421_run0_eq

def box27686_27_gram421 : Tree 12 := .close 31 0xa981a971a94197318190981071949174978390839173809191809810917497839840983084a7807387a187a3a341403184934371437575a154a1a471a371
private theorem box27686_27_gram421_checked : box27686_27_gram421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram420_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram421_run (by decide +kernel)

private def box27686_27_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram420_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_27_gram422_run0 : Option (Grid 12) := box27686_27_gram422_run0Rows.map Grid.ofRows
private theorem box27686_27_gram422_run0_eq : (box27686_27_gram420_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_27_gram422_run0 := by decide +kernel

private theorem box27686_27_gram422_run : box27686_27_gram420_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_27_gram422_run0 :=
  box27686_27_gram422_run0_eq

private def box27686_27_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram422_run0 0 0 3 7 (8754010218727) false).map Grid.toRows)
private def box27686_27_gram422_left : Option (Grid 12) := box27686_27_gram422_leftRows.map Grid.ofRows
private theorem box27686_27_gram422_left_eq : splitChild? row27686Orientation.signs box27686_27_gram422_run0 0 0 3 7 (8754010218727) false = box27686_27_gram422_left := by decide +kernel

private def box27686_27_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram422_run0 0 0 3 7 (8754010218727) true).map Grid.toRows)
private def box27686_27_gram422_right : Option (Grid 12) := box27686_27_gram422_rightRows.map Grid.ofRows
private theorem box27686_27_gram422_right_eq : splitChild? row27686Orientation.signs box27686_27_gram422_run0 0 0 3 7 (8754010218727) true = box27686_27_gram422_right := by decide +kernel

private def box27686_27_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram422_left.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
private def box27686_27_gram423_run0 : Option (Grid 12) := box27686_27_gram423_run0Rows.map Grid.ofRows
private theorem box27686_27_gram423_run0_eq : (box27686_27_gram422_left.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_27_gram423_run0 := by decide +kernel

private theorem box27686_27_gram423_run : box27686_27_gram422_left.bind (run row27686Orientation.signs 2 0x91434371) = box27686_27_gram423_run0 :=
  box27686_27_gram423_run0_eq

private def box27686_27_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram423_run0 0 0 1 7 (-107299416468304) false).map Grid.toRows)
private def box27686_27_gram423_left : Option (Grid 12) := box27686_27_gram423_leftRows.map Grid.ofRows
private theorem box27686_27_gram423_left_eq : splitChild? row27686Orientation.signs box27686_27_gram423_run0 0 0 1 7 (-107299416468304) false = box27686_27_gram423_left := by decide +kernel

private def box27686_27_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram423_run0 0 0 1 7 (-107299416468304) true).map Grid.toRows)
private def box27686_27_gram423_right : Option (Grid 12) := box27686_27_gram423_rightRows.map Grid.ofRows
private theorem box27686_27_gram423_right_eq : splitChild? row27686Orientation.signs box27686_27_gram423_run0 0 0 1 7 (-107299416468304) true = box27686_27_gram423_right := by decide +kernel

private def box27686_27_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram423_left.bind (run row27686Orientation.signs 19 0x40a880a7a09487938493a9839873a07380739871a341974087a39143a471a371437197317031))).map Grid.toRows)
private def box27686_27_gram424_run0 : Option (Grid 12) := box27686_27_gram424_run0Rows.map Grid.ofRows
private theorem box27686_27_gram424_run0_eq : (box27686_27_gram423_left.bind (run row27686Orientation.signs 19 0x40a880a7a09487938493a9839873a07380739871a341974087a39143a471a371437197317031)) = box27686_27_gram424_run0 := by decide +kernel

private theorem box27686_27_gram424_run : box27686_27_gram423_left.bind (run row27686Orientation.signs 19 0x40a880a7a09487938493a9839873a07380739871a341974087a39143a471a371437197317031) = box27686_27_gram424_run0 :=
  box27686_27_gram424_run0_eq

def box27686_27_gram424 : Tree 12 := .close 19 0x40a880a7a09487938493a9839873a07380739871a341974087a39143a471a371437197317031
private theorem box27686_27_gram424_checked : box27686_27_gram424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram423_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram424_run (by decide +kernel)

private def box27686_27_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram423_right.bind (run row27686Orientation.signs 26 0x91749783917387a19783817387a1874181738471879384939740981087a381738073a3419731403187a39143a471a37143717031))).map Grid.toRows)
private def box27686_27_gram425_run0 : Option (Grid 12) := box27686_27_gram425_run0Rows.map Grid.ofRows
private theorem box27686_27_gram425_run0_eq : (box27686_27_gram423_right.bind (run row27686Orientation.signs 26 0x91749783917387a19783817387a1874181738471879384939740981087a381738073a3419731403187a39143a471a37143717031)) = box27686_27_gram425_run0 := by decide +kernel

private theorem box27686_27_gram425_run : box27686_27_gram423_right.bind (run row27686Orientation.signs 26 0x91749783917387a19783817387a1874181738471879384939740981087a381738073a3419731403187a39143a471a37143717031) = box27686_27_gram425_run0 :=
  box27686_27_gram425_run0_eq

def box27686_27_gram425 : Tree 12 := .close 26 0x91749783917387a19783817387a1874181738471879384939740981087a381738073a3419731403187a39143a471a37143717031
private theorem box27686_27_gram425_checked : box27686_27_gram425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram423_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram425_run (by decide +kernel)

def box27686_27_gram423 : Tree 12 := .split 2 0x91434371 1 7 (-107299416468304) box27686_27_gram424 box27686_27_gram425
private theorem box27686_27_gram423_checked : box27686_27_gram423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram422_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram423_run box27686_27_gram423_left_eq box27686_27_gram423_right_eq box27686_27_gram424_checked box27686_27_gram425_checked

private def box27686_27_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram422_right.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
private def box27686_27_gram426_run0 : Option (Grid 12) := box27686_27_gram426_run0Rows.map Grid.ofRows
private theorem box27686_27_gram426_run0_eq : (box27686_27_gram422_right.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_27_gram426_run0 := by decide +kernel

private theorem box27686_27_gram426_run : box27686_27_gram422_right.bind (run row27686Orientation.signs 2 0x91434371) = box27686_27_gram426_run0 :=
  box27686_27_gram426_run0_eq

private def box27686_27_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram426_run0 0 0 1 7 (-107299416468304) false).map Grid.toRows)
private def box27686_27_gram426_left : Option (Grid 12) := box27686_27_gram426_leftRows.map Grid.ofRows
private theorem box27686_27_gram426_left_eq : splitChild? row27686Orientation.signs box27686_27_gram426_run0 0 0 1 7 (-107299416468304) false = box27686_27_gram426_left := by decide +kernel

private def box27686_27_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram426_run0 0 0 1 7 (-107299416468304) true).map Grid.toRows)
private def box27686_27_gram426_right : Option (Grid 12) := box27686_27_gram426_rightRows.map Grid.ofRows
private theorem box27686_27_gram426_right_eq : splitChild? row27686Orientation.signs box27686_27_gram426_run0 0 0 1 7 (-107299416468304) true = box27686_27_gram426_right := by decide +kernel

private def box27686_27_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram426_left.bind (run row27686Orientation.signs 16 0xa094a9839873a0739871a3414031974087a391739143a471a371437197317031))).map Grid.toRows)
private def box27686_27_gram427_run0 : Option (Grid 12) := box27686_27_gram427_run0Rows.map Grid.ofRows
private theorem box27686_27_gram427_run0_eq : (box27686_27_gram426_left.bind (run row27686Orientation.signs 16 0xa094a9839873a0739871a3414031974087a391739143a471a371437197317031)) = box27686_27_gram427_run0 := by decide +kernel

private theorem box27686_27_gram427_run : box27686_27_gram426_left.bind (run row27686Orientation.signs 16 0xa094a9839873a0739871a3414031974087a391739143a471a371437197317031) = box27686_27_gram427_run0 :=
  box27686_27_gram427_run0_eq

def box27686_27_gram427 : Tree 12 := .close 16 0xa094a9839873a0739871a3414031974087a391739143a471a371437197317031
private theorem box27686_27_gram427_checked : box27686_27_gram427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram426_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram427_run (by decide +kernel)

private def box27686_27_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram426_right.bind (run row27686Orientation.signs 19 0x40a880a7a09487938493a9839873a073807398719740a3419731403187a3a471a37143717031))).map Grid.toRows)
private def box27686_27_gram428_run0 : Option (Grid 12) := box27686_27_gram428_run0Rows.map Grid.ofRows
private theorem box27686_27_gram428_run0_eq : (box27686_27_gram426_right.bind (run row27686Orientation.signs 19 0x40a880a7a09487938493a9839873a073807398719740a3419731403187a3a471a37143717031)) = box27686_27_gram428_run0 := by decide +kernel

private theorem box27686_27_gram428_run : box27686_27_gram426_right.bind (run row27686Orientation.signs 19 0x40a880a7a09487938493a9839873a073807398719740a3419731403187a3a471a37143717031) = box27686_27_gram428_run0 :=
  box27686_27_gram428_run0_eq

def box27686_27_gram428 : Tree 12 := .close 19 0x40a880a7a09487938493a9839873a073807398719740a3419731403187a3a471a37143717031
private theorem box27686_27_gram428_checked : box27686_27_gram428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram426_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram428_run (by decide +kernel)

def box27686_27_gram426 : Tree 12 := .split 2 0x91434371 1 7 (-107299416468304) box27686_27_gram427 box27686_27_gram428
private theorem box27686_27_gram426_checked : box27686_27_gram426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram422_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram426_run box27686_27_gram426_left_eq box27686_27_gram426_right_eq box27686_27_gram427_checked box27686_27_gram428_checked

def box27686_27_gram422 : Tree 12 := .split 4 0x437575a154a1a471 3 7 (8754010218727) box27686_27_gram423 box27686_27_gram426
private theorem box27686_27_gram422_checked : box27686_27_gram422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram420_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram422_run box27686_27_gram422_left_eq box27686_27_gram422_right_eq box27686_27_gram423_checked box27686_27_gram426_checked

def box27686_27_gram420 : Tree 12 := .split 1 0x7031 1 10 (96003797649717) box27686_27_gram421 box27686_27_gram422
private theorem box27686_27_gram420_checked : box27686_27_gram420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram419_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram420_run box27686_27_gram420_left_eq box27686_27_gram420_right_eq box27686_27_gram421_checked box27686_27_gram422_checked

private def box27686_27_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram419_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_27_gram429_run0 : Option (Grid 12) := box27686_27_gram429_run0Rows.map Grid.ofRows
private theorem box27686_27_gram429_run0_eq : (box27686_27_gram419_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_27_gram429_run0 := by decide +kernel

private theorem box27686_27_gram429_run : box27686_27_gram419_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_27_gram429_run0 :=
  box27686_27_gram429_run0_eq

private def box27686_27_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram429_run0 0 0 1 10 (96003797649717) false).map Grid.toRows)
private def box27686_27_gram429_left : Option (Grid 12) := box27686_27_gram429_leftRows.map Grid.ofRows
private theorem box27686_27_gram429_left_eq : splitChild? row27686Orientation.signs box27686_27_gram429_run0 0 0 1 10 (96003797649717) false = box27686_27_gram429_left := by decide +kernel

private def box27686_27_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram429_run0 0 0 1 10 (96003797649717) true).map Grid.toRows)
private def box27686_27_gram429_right : Option (Grid 12) := box27686_27_gram429_rightRows.map Grid.ofRows
private theorem box27686_27_gram429_right_eq : splitChild? row27686Orientation.signs box27686_27_gram429_run0 0 0 1 10 (96003797649717) true = box27686_27_gram429_right := by decide +kernel

private def box27686_27_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram429_left.bind (run row27686Orientation.signs 18 0x817387a191749783817387a198408471983084a78173807387a1817387a187a3a471a371))).map Grid.toRows)
private def box27686_27_gram430_run0 : Option (Grid 12) := box27686_27_gram430_run0Rows.map Grid.ofRows
private theorem box27686_27_gram430_run0_eq : (box27686_27_gram429_left.bind (run row27686Orientation.signs 18 0x817387a191749783817387a198408471983084a78173807387a1817387a187a3a471a371)) = box27686_27_gram430_run0 := by decide +kernel

private theorem box27686_27_gram430_run : box27686_27_gram429_left.bind (run row27686Orientation.signs 18 0x817387a191749783817387a198408471983084a78173807387a1817387a187a3a471a371) = box27686_27_gram430_run0 :=
  box27686_27_gram430_run0_eq

private def box27686_27_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram430_run0 0 0 3 7 (8754010218727) false).map Grid.toRows)
private def box27686_27_gram430_left : Option (Grid 12) := box27686_27_gram430_leftRows.map Grid.ofRows
private theorem box27686_27_gram430_left_eq : splitChild? row27686Orientation.signs box27686_27_gram430_run0 0 0 3 7 (8754010218727) false = box27686_27_gram430_left := by decide +kernel

private def box27686_27_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram430_run0 0 0 3 7 (8754010218727) true).map Grid.toRows)
private def box27686_27_gram430_right : Option (Grid 12) := box27686_27_gram430_rightRows.map Grid.ofRows
private theorem box27686_27_gram430_right_eq : splitChild? row27686Orientation.signs box27686_27_gram430_run0 0 0 3 7 (8754010218727) true = box27686_27_gram430_right := by decide +kernel

private def box27686_27_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram430_left.bind (run row27686Orientation.signs 28 0x819791879174879381939783987387a1973181909810719491749783908398739173807387a180919731917497839173817387a170319810))).map Grid.toRows)
private def box27686_27_gram431_run0 : Option (Grid 12) := box27686_27_gram431_run0Rows.map Grid.ofRows
private theorem box27686_27_gram431_run0_eq : (box27686_27_gram430_left.bind (run row27686Orientation.signs 28 0x819791879174879381939783987387a1973181909810719491749783908398739173807387a180919731917497839173817387a170319810)) = box27686_27_gram431_run0 := by decide +kernel

private theorem box27686_27_gram431_run : box27686_27_gram430_left.bind (run row27686Orientation.signs 28 0x819791879174879381939783987387a1973181909810719491749783908398739173807387a180919731917497839173817387a170319810) = box27686_27_gram431_run0 :=
  box27686_27_gram431_run0_eq

def box27686_27_gram431 : Tree 12 := .close 28 0x819791879174879381939783987387a1973181909810719491749783908398739173807387a180919731917497839173817387a170319810
private theorem box27686_27_gram431_checked : box27686_27_gram431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram430_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram431_run (by decide +kernel)

private def box27686_27_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram430_right.bind (run row27686Orientation.signs 15 0x7193978387a18190719491749783908398739173807387a1809197317031))).map Grid.toRows)
private def box27686_27_gram432_run0 : Option (Grid 12) := box27686_27_gram432_run0Rows.map Grid.ofRows
private theorem box27686_27_gram432_run0_eq : (box27686_27_gram430_right.bind (run row27686Orientation.signs 15 0x7193978387a18190719491749783908398739173807387a1809197317031)) = box27686_27_gram432_run0 := by decide +kernel

private theorem box27686_27_gram432_run : box27686_27_gram430_right.bind (run row27686Orientation.signs 15 0x7193978387a18190719491749783908398739173807387a1809197317031) = box27686_27_gram432_run0 :=
  box27686_27_gram432_run0_eq

def box27686_27_gram432 : Tree 12 := .close 15 0x7193978387a18190719491749783908398739173807387a1809197317031
private theorem box27686_27_gram432_checked : box27686_27_gram432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram430_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram432_run (by decide +kernel)

def box27686_27_gram430 : Tree 12 := .split 18 0x817387a191749783817387a198408471983084a78173807387a1817387a187a3a471a371 3 7 (8754010218727) box27686_27_gram431 box27686_27_gram432
private theorem box27686_27_gram430_checked : box27686_27_gram430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram429_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram430_run box27686_27_gram430_left_eq box27686_27_gram430_right_eq box27686_27_gram431_checked box27686_27_gram432_checked

private def box27686_27_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram429_right.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_27_gram433_run0 : Option (Grid 12) := box27686_27_gram433_run0Rows.map Grid.ofRows
private theorem box27686_27_gram433_run0_eq : (box27686_27_gram429_right.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_27_gram433_run0 := by decide +kernel

private theorem box27686_27_gram433_run : box27686_27_gram429_right.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_27_gram433_run0 :=
  box27686_27_gram433_run0_eq

private def box27686_27_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram433_run0 0 0 3 7 (8754010218727) false).map Grid.toRows)
private def box27686_27_gram433_left : Option (Grid 12) := box27686_27_gram433_leftRows.map Grid.ofRows
private theorem box27686_27_gram433_left_eq : splitChild? row27686Orientation.signs box27686_27_gram433_run0 0 0 3 7 (8754010218727) false = box27686_27_gram433_left := by decide +kernel

private def box27686_27_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram433_run0 0 0 3 7 (8754010218727) true).map Grid.toRows)
private def box27686_27_gram433_right : Option (Grid 12) := box27686_27_gram433_rightRows.map Grid.ofRows
private theorem box27686_27_gram433_right_eq : splitChild? row27686Orientation.signs box27686_27_gram433_run0 0 0 3 7 (8754010218727) true = box27686_27_gram433_right := by decide +kernel

private theorem box27686_27_gram434_run : box27686_27_gram433_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram433_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram433_left

private def box27686_27_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram433_left 0 0 1 7 (-84708178831133) false).map Grid.toRows)
private def box27686_27_gram434_left : Option (Grid 12) := box27686_27_gram434_leftRows.map Grid.ofRows
private theorem box27686_27_gram434_left_eq : splitChild? row27686Orientation.signs box27686_27_gram433_left 0 0 1 7 (-84708178831133) false = box27686_27_gram434_left := by decide +kernel

private def box27686_27_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram433_left 0 0 1 7 (-84708178831133) true).map Grid.toRows)
private def box27686_27_gram434_right : Option (Grid 12) := box27686_27_gram434_rightRows.map Grid.ofRows
private theorem box27686_27_gram434_right_eq : splitChild? row27686Orientation.signs box27686_27_gram433_left 0 0 1 7 (-84708178831133) true = box27686_27_gram434_right := by decide +kernel

private def box27686_27_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram434_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b39852b6b2659873b573b27387a1b78187419731b398b198b7949174b193978398739173817387a19731b398917497839873817387a18741817387a197418741917381738741849397838471981084735273817380735371327087a3914375a1a37143717031))).map Grid.toRows)
private def box27686_27_gram435_run0 : Option (Grid 12) := box27686_27_gram435_run0Rows.map Grid.ofRows
private theorem box27686_27_gram435_run0_eq : (box27686_27_gram434_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b39852b6b2659873b573b27387a1b78187419731b398b198b7949174b193978398739173817387a19731b398917497839873817387a18741817387a197418741917381738741849397838471981084735273817380735371327087a3914375a1a37143717031)) = box27686_27_gram435_run0 := by decide +kernel

private def box27686_27_gram435_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram435_run0.bind (run row27686Orientation.signs 24 0xb265b573b273b753b732b39852b6b2659873b573b27387a1b78187419731b398b198b7949174b1939783987391738173))).map Grid.toRows)
private def box27686_27_gram435_run32 : Option (Grid 12) := box27686_27_gram435_run32Rows.map Grid.ofRows
private theorem box27686_27_gram435_run32_eq : (box27686_27_gram435_run0.bind (run row27686Orientation.signs 24 0xb265b573b273b753b732b39852b6b2659873b573b27387a1b78187419731b398b198b7949174b1939783987391738173)) = box27686_27_gram435_run32 := by decide +kernel

private theorem box27686_27_gram435_run : box27686_27_gram434_left.bind (run row27686Orientation.signs 56 0xb265b573b273b753b732b39852b6b2659873b573b27387a1b78187419731b398b198b7949174b193978398739173817387a19731b398917497839873817387a18741817387a197418741917381738741849397838471981084735273817380735371327087a3914375a1a37143717031) = box27686_27_gram435_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xb265b573b273b753b732b39852b6b2659873b573b27387a1b78187419731b398b198b7949174b193978398739173817387a19731b398917497839873817387a18741817387a197418741917381738741849397838471981084735273817380735371327087a3914375a1a37143717031 box27686_27_gram435_run0_eq (box27686_27_gram435_run32_eq)

def box27686_27_gram435 : Tree 12 := .close 56 0xb265b573b273b753b732b39852b6b2659873b573b27387a1b78187419731b398b198b7949174b193978398739173817387a19731b398917497839873817387a18741817387a197418741917381738741849397838471981084735273817380735371327087a3914375a1a37143717031
private theorem box27686_27_gram435_checked : box27686_27_gram435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram434_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram435_run (by decide +kernel)

private def box27686_27_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram434_right.bind (run row27686Orientation.signs 32 0x817387a184718741817387a184718741817387a18741817387a18741817387a18741817387a18741817387a18741817387418493817387419840849384719840849384738173217380739871537197314031327087a3914375a1a371637143717031))).map Grid.toRows)
private def box27686_27_gram436_run0 : Option (Grid 12) := box27686_27_gram436_run0Rows.map Grid.ofRows
private theorem box27686_27_gram436_run0_eq : (box27686_27_gram434_right.bind (run row27686Orientation.signs 32 0x817387a184718741817387a184718741817387a18741817387a18741817387a18741817387a18741817387a18741817387418493817387419840849384719840849384738173217380739871537197314031327087a3914375a1a371637143717031)) = box27686_27_gram436_run0 := by decide +kernel

private def box27686_27_gram436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram436_run0.bind (run row27686Orientation.signs 17 0x817387a184718741817387a184718741817387a18741817387a18741817387a18741))).map Grid.toRows)
private def box27686_27_gram436_run32 : Option (Grid 12) := box27686_27_gram436_run32Rows.map Grid.ofRows
private theorem box27686_27_gram436_run32_eq : (box27686_27_gram436_run0.bind (run row27686Orientation.signs 17 0x817387a184718741817387a184718741817387a18741817387a18741817387a18741)) = box27686_27_gram436_run32 := by decide +kernel

private theorem box27686_27_gram436_run : box27686_27_gram434_right.bind (run row27686Orientation.signs 49 0x817387a184718741817387a184718741817387a18741817387a18741817387a18741817387a18741817387a18741817387418493817387419840849384719840849384738173217380739871537197314031327087a3914375a1a371637143717031) = box27686_27_gram436_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x817387a184718741817387a184718741817387a18741817387a18741817387a18741817387a18741817387a18741817387418493817387419840849384719840849384738173217380739871537197314031327087a3914375a1a371637143717031 box27686_27_gram436_run0_eq (box27686_27_gram436_run32_eq)

private def box27686_27_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram436_run32 0 0 1 10 (107299416468302) false).map Grid.toRows)
private def box27686_27_gram436_left : Option (Grid 12) := box27686_27_gram436_leftRows.map Grid.ofRows
private theorem box27686_27_gram436_left_eq : splitChild? row27686Orientation.signs box27686_27_gram436_run32 0 0 1 10 (107299416468302) false = box27686_27_gram436_left := by decide +kernel

private def box27686_27_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram436_run32 0 0 1 10 (107299416468302) true).map Grid.toRows)
private def box27686_27_gram436_right : Option (Grid 12) := box27686_27_gram436_rightRows.map Grid.ofRows
private theorem box27686_27_gram436_right_eq : splitChild? row27686Orientation.signs box27686_27_gram436_run32 0 0 1 10 (107299416468302) true = box27686_27_gram436_right := by decide +kernel

private def box27686_27_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram436_left.bind (run row27686Orientation.signs 19 0xb265b573b2735273b753b781b398b198987387a153719731b794b19491749783817387a175a1))).map Grid.toRows)
private def box27686_27_gram437_run0 : Option (Grid 12) := box27686_27_gram437_run0Rows.map Grid.ofRows
private theorem box27686_27_gram437_run0_eq : (box27686_27_gram436_left.bind (run row27686Orientation.signs 19 0xb265b573b2735273b753b781b398b198987387a153719731b794b19491749783817387a175a1)) = box27686_27_gram437_run0 := by decide +kernel

private theorem box27686_27_gram437_run : box27686_27_gram436_left.bind (run row27686Orientation.signs 19 0xb265b573b2735273b753b781b398b198987387a153719731b794b19491749783817387a175a1) = box27686_27_gram437_run0 :=
  box27686_27_gram437_run0_eq

def box27686_27_gram437 : Tree 12 := .close 19 0xb265b573b2735273b753b781b398b198987387a153719731b794b19491749783817387a175a1
private theorem box27686_27_gram437_checked : box27686_27_gram437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram436_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram437_run (by decide +kernel)

private def box27686_27_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram436_right.bind (run row27686Orientation.signs 32 0x409898b696a5a6859574a693957396818621a940984086b996b8917490a39783857382738173807387a1809196718471874197318621a940984061a5917490a397838273917381738073a6537653635287a1809184718741a9406320917490a3a9839783527391738173a073605287a18471547153718741a341a940a983978352738173a073507387a175a184a1a4718741a341))).map Grid.toRows)
private def box27686_27_gram438_run0 : Option (Grid 12) := box27686_27_gram438_run0Rows.map Grid.ofRows
private theorem box27686_27_gram438_run0_eq : (box27686_27_gram436_right.bind (run row27686Orientation.signs 32 0x409898b696a5a6859574a693957396818621a940984086b996b8917490a39783857382738173807387a1809196718471874197318621a940984061a5917490a397838273917381738073a6537653635287a1809184718741a9406320917490a3a9839783527391738173a073605287a18471547153718741a341a940a983978352738173a073507387a175a184a1a4718741a341)) = box27686_27_gram438_run0 := by decide +kernel

private def box27686_27_gram438_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram438_run0.bind (run row27686Orientation.signs 32 0x409898b696a5a6859574a693957396818621a940984086b996b8917490a39783857382738173807387a1809196718471874197318621a940984061a5917490a397838273917381738073a6537653635287a18091))).map Grid.toRows)
private def box27686_27_gram438_run32 : Option (Grid 12) := box27686_27_gram438_run32Rows.map Grid.ofRows
private theorem box27686_27_gram438_run32_eq : (box27686_27_gram438_run0.bind (run row27686Orientation.signs 32 0x409898b696a5a6859574a693957396818621a940984086b996b8917490a39783857382738173807387a1809196718471874197318621a940984061a5917490a397838273917381738073a6537653635287a18091)) = box27686_27_gram438_run32 := by decide +kernel

private def box27686_27_gram438_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram438_run32.bind (run row27686Orientation.signs 10 0x409898b696a5a6859574a693957396818621a940))).map Grid.toRows)
private def box27686_27_gram438_run64 : Option (Grid 12) := box27686_27_gram438_run64Rows.map Grid.ofRows
private theorem box27686_27_gram438_run64_eq : (box27686_27_gram438_run32.bind (run row27686Orientation.signs 10 0x409898b696a5a6859574a693957396818621a940)) = box27686_27_gram438_run64 := by decide +kernel

private theorem box27686_27_gram438_run : box27686_27_gram436_right.bind (run row27686Orientation.signs 74 0x409898b696a5a6859574a693957396818621a940984086b996b8917490a39783857382738173807387a1809196718471874197318621a940984061a5917490a397838273917381738073a6537653635287a1809184718741a9406320917490a3a9839783527391738173a073605287a18471547153718741a341a940a983978352738173a073507387a175a184a1a4718741a341) = box27686_27_gram438_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x409898b696a5a6859574a693957396818621a940984086b996b8917490a39783857382738173807387a1809196718471874197318621a940984061a5917490a397838273917381738073a6537653635287a1809184718741a9406320917490a3a9839783527391738173a073605287a18471547153718741a341a940a983978352738173a073507387a175a184a1a4718741a341 box27686_27_gram438_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x409898b696a5a6859574a693957396818621a940984086b996b8917490a39783857382738173807387a1809196718471874197318621a940984061a5917490a397838273917381738073a6537653635287a18091 box27686_27_gram438_run32_eq (box27686_27_gram438_run64_eq))

def box27686_27_gram438 : Tree 12 := .close 74 0x409898b696a5a6859574a693957396818621a940984086b996b8917490a39783857382738173807387a1809196718471874197318621a940984061a5917490a397838273917381738073a6537653635287a1809184718741a9406320917490a3a9839783527391738173a073605287a18471547153718741a341a940a983978352738173a073507387a175a184a1a4718741a341
private theorem box27686_27_gram438_checked : box27686_27_gram438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram436_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram438_run (by decide +kernel)

def box27686_27_gram436 : Tree 12 := .split 49 0x817387a184718741817387a184718741817387a18741817387a18741817387a18741817387a18741817387a18741817387418493817387419840849384719840849384738173217380739871537197314031327087a3914375a1a371637143717031 1 10 (107299416468302) box27686_27_gram437 box27686_27_gram438
private theorem box27686_27_gram436_checked : box27686_27_gram436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram434_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram436_run box27686_27_gram436_left_eq box27686_27_gram436_right_eq box27686_27_gram437_checked box27686_27_gram438_checked

def box27686_27_gram434 : Tree 12 := .split 0 0x0 1 7 (-84708178831133) box27686_27_gram435 box27686_27_gram436
private theorem box27686_27_gram434_checked : box27686_27_gram434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram433_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram434_run box27686_27_gram434_left_eq box27686_27_gram434_right_eq box27686_27_gram435_checked box27686_27_gram436_checked

private def box27686_27_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram433_right.bind (run row27686Orientation.signs 2 0xa3414371))).map Grid.toRows)
private def box27686_27_gram439_run0 : Option (Grid 12) := box27686_27_gram439_run0Rows.map Grid.ofRows
private theorem box27686_27_gram439_run0_eq : (box27686_27_gram433_right.bind (run row27686Orientation.signs 2 0xa3414371)) = box27686_27_gram439_run0 := by decide +kernel

private theorem box27686_27_gram439_run : box27686_27_gram433_right.bind (run row27686Orientation.signs 2 0xa3414371) = box27686_27_gram439_run0 :=
  box27686_27_gram439_run0_eq

private def box27686_27_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram439_run0 0 0 1 7 (-84708178831133) false).map Grid.toRows)
private def box27686_27_gram439_left : Option (Grid 12) := box27686_27_gram439_leftRows.map Grid.ofRows
private theorem box27686_27_gram439_left_eq : splitChild? row27686Orientation.signs box27686_27_gram439_run0 0 0 1 7 (-84708178831133) false = box27686_27_gram439_left := by decide +kernel

private def box27686_27_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram439_run0 0 0 1 7 (-84708178831133) true).map Grid.toRows)
private def box27686_27_gram439_right : Option (Grid 12) := box27686_27_gram439_rightRows.map Grid.ofRows
private theorem box27686_27_gram439_right_eq : splitChild? row27686Orientation.signs box27686_27_gram439_run0 0 0 1 7 (-84708178831133) true = box27686_27_gram439_right := by decide +kernel

private def box27686_27_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram439_left.bind (run row27686Orientation.signs 32 0x91749783917387a1819098109174978390839873807387a18091973191749783817387a187419173817387418493978381738471874184a0981087a384938173a07380739871a3419731403187a39143a471a37143717031))).map Grid.toRows)
private def box27686_27_gram440_run0 : Option (Grid 12) := box27686_27_gram440_run0Rows.map Grid.ofRows
private theorem box27686_27_gram440_run0_eq : (box27686_27_gram439_left.bind (run row27686Orientation.signs 32 0x91749783917387a1819098109174978390839873807387a18091973191749783817387a187419173817387418493978381738471874184a0981087a384938173a07380739871a3419731403187a39143a471a37143717031)) = box27686_27_gram440_run0 := by decide +kernel

private def box27686_27_gram440_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram440_run0.bind (run row27686Orientation.signs 12 0x91749783917387a1819098109174978390839873807387a1))).map Grid.toRows)
private def box27686_27_gram440_run32 : Option (Grid 12) := box27686_27_gram440_run32Rows.map Grid.ofRows
private theorem box27686_27_gram440_run32_eq : (box27686_27_gram440_run0.bind (run row27686Orientation.signs 12 0x91749783917387a1819098109174978390839873807387a1)) = box27686_27_gram440_run32 := by decide +kernel

private theorem box27686_27_gram440_run : box27686_27_gram439_left.bind (run row27686Orientation.signs 44 0x91749783917387a1819098109174978390839873807387a18091973191749783817387a187419173817387418493978381738471874184a0981087a384938173a07380739871a3419731403187a39143a471a37143717031) = box27686_27_gram440_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x91749783917387a1819098109174978390839873807387a18091973191749783817387a187419173817387418493978381738471874184a0981087a384938173a07380739871a3419731403187a39143a471a37143717031 box27686_27_gram440_run0_eq (box27686_27_gram440_run32_eq)

def box27686_27_gram440 : Tree 12 := .close 44 0x91749783917387a1819098109174978390839873807387a18091973191749783817387a187419173817387418493978381738471874184a0981087a384938173a07380739871a3419731403187a39143a471a37143717031
private theorem box27686_27_gram440_checked : box27686_27_gram440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram439_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram440_run (by decide +kernel)

private def box27686_27_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram439_right.bind (run row27686Orientation.signs 32 0xb398b198b794917497838173807387a18091847190319840917497838173807387a18091847187419031917497839173817387a184718741b1939783817387a184718741b398817387a18471874198408173807387a184718741817387a1817387a187418493817387419840849381738471981087a3847380735371a3414031327087a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_27_gram441_run0 : Option (Grid 12) := box27686_27_gram441_run0Rows.map Grid.ofRows
private theorem box27686_27_gram441_run0_eq : (box27686_27_gram439_right.bind (run row27686Orientation.signs 32 0xb398b198b794917497838173807387a18091847190319840917497838173807387a18091847187419031917497839173817387a184718741b1939783817387a184718741b398817387a18471874198408173807387a184718741817387a1817387a187418493817387419840849381738471981087a3847380735371a3414031327087a3914375a1a471a37143717031)) = box27686_27_gram441_run0 := by decide +kernel

private def box27686_27_gram441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram441_run0.bind (run row27686Orientation.signs 32 0xb398b198b794917497838173807387a18091847190319840917497838173807387a18091847187419031917497839173817387a184718741b1939783817387a184718741b398817387a1847187419840))).map Grid.toRows)
private def box27686_27_gram441_run32 : Option (Grid 12) := box27686_27_gram441_run32Rows.map Grid.ofRows
private theorem box27686_27_gram441_run32_eq : (box27686_27_gram441_run0.bind (run row27686Orientation.signs 32 0xb398b198b794917497838173807387a18091847190319840917497838173807387a18091847187419031917497839173817387a184718741b1939783817387a184718741b398817387a1847187419840)) = box27686_27_gram441_run32 := by decide +kernel

private def box27686_27_gram441_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram441_run32.bind (run row27686Orientation.signs 8 0xb398b198b794917497838173807387a1))).map Grid.toRows)
private def box27686_27_gram441_run64 : Option (Grid 12) := box27686_27_gram441_run64Rows.map Grid.ofRows
private theorem box27686_27_gram441_run64_eq : (box27686_27_gram441_run32.bind (run row27686Orientation.signs 8 0xb398b198b794917497838173807387a1)) = box27686_27_gram441_run64 := by decide +kernel

private theorem box27686_27_gram441_run : box27686_27_gram439_right.bind (run row27686Orientation.signs 72 0xb398b198b794917497838173807387a18091847190319840917497838173807387a18091847187419031917497839173817387a184718741b1939783817387a184718741b398817387a18471874198408173807387a184718741817387a1817387a187418493817387419840849381738471981087a3847380735371a3414031327087a3914375a1a471a37143717031) = box27686_27_gram441_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0xb398b198b794917497838173807387a18091847190319840917497838173807387a18091847187419031917497839173817387a184718741b1939783817387a184718741b398817387a18471874198408173807387a184718741817387a1817387a187418493817387419840849381738471981087a3847380735371a3414031327087a3914375a1a471a37143717031 box27686_27_gram441_run0_eq (run_from_eq row27686Orientation.signs 32 8 0xb398b198b794917497838173807387a18091847190319840917497838173807387a18091847187419031917497839173817387a184718741b1939783817387a184718741b398817387a1847187419840 box27686_27_gram441_run32_eq (box27686_27_gram441_run64_eq))

private def box27686_27_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram441_run64 0 0 1 10 (107299416468302) false).map Grid.toRows)
private def box27686_27_gram441_left : Option (Grid 12) := box27686_27_gram441_leftRows.map Grid.ofRows
private theorem box27686_27_gram441_left_eq : splitChild? row27686Orientation.signs box27686_27_gram441_run64 0 0 1 10 (107299416468302) false = box27686_27_gram441_left := by decide +kernel

private def box27686_27_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram441_run64 0 0 1 10 (107299416468302) true).map Grid.toRows)
private def box27686_27_gram441_right : Option (Grid 12) := box27686_27_gram441_rightRows.map Grid.ofRows
private theorem box27686_27_gram441_right_eq : splitChild? row27686Orientation.signs box27686_27_gram441_run64 0 0 1 10 (107299416468302) true = box27686_27_gram441_right := by decide +kernel

private def box27686_27_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram441_left.bind (run row27686Orientation.signs 10 0xa981a971973181909180981091749783807387a1))).map Grid.toRows)
private def box27686_27_gram442_run0 : Option (Grid 12) := box27686_27_gram442_run0Rows.map Grid.ofRows
private theorem box27686_27_gram442_run0_eq : (box27686_27_gram441_left.bind (run row27686Orientation.signs 10 0xa981a971973181909180981091749783807387a1)) = box27686_27_gram442_run0 := by decide +kernel

private theorem box27686_27_gram442_run : box27686_27_gram441_left.bind (run row27686Orientation.signs 10 0xa981a971973181909180981091749783807387a1) = box27686_27_gram442_run0 :=
  box27686_27_gram442_run0_eq

def box27686_27_gram442 : Tree 12 := .close 10 0xa981a971973181909180981091749783807387a1
private theorem box27686_27_gram442_checked : box27686_27_gram442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram441_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram442_run (by decide +kernel)

private def box27686_27_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram441_right.bind (run row27686Orientation.signs 30 0xb265b573b2735273b753b352b732b7815371b2a8b398b19852b6b785b26591749783b5738573b273a2738273527387a175a1ba81b7818741a3419840))).map Grid.toRows)
private def box27686_27_gram443_run0 : Option (Grid 12) := box27686_27_gram443_run0Rows.map Grid.ofRows
private theorem box27686_27_gram443_run0_eq : (box27686_27_gram441_right.bind (run row27686Orientation.signs 30 0xb265b573b2735273b753b352b732b7815371b2a8b398b19852b6b785b26591749783b5738573b273a2738273527387a175a1ba81b7818741a3419840)) = box27686_27_gram443_run0 := by decide +kernel

private theorem box27686_27_gram443_run : box27686_27_gram441_right.bind (run row27686Orientation.signs 30 0xb265b573b2735273b753b352b732b7815371b2a8b398b19852b6b785b26591749783b5738573b273a2738273527387a175a1ba81b7818741a3419840) = box27686_27_gram443_run0 :=
  box27686_27_gram443_run0_eq

def box27686_27_gram443 : Tree 12 := .close 30 0xb265b573b2735273b753b352b732b7815371b2a8b398b19852b6b785b26591749783b5738573b273a2738273527387a175a1ba81b7818741a3419840
private theorem box27686_27_gram443_checked : box27686_27_gram443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram441_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram443_run (by decide +kernel)

def box27686_27_gram441 : Tree 12 := .split 72 0xb398b198b794917497838173807387a18091847190319840917497838173807387a18091847187419031917497839173817387a184718741b1939783817387a184718741b398817387a18471874198408173807387a184718741817387a1817387a187418493817387419840849381738471981087a3847380735371a3414031327087a3914375a1a471a37143717031 1 10 (107299416468302) box27686_27_gram442 box27686_27_gram443
private theorem box27686_27_gram441_checked : box27686_27_gram441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram439_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram441_run box27686_27_gram441_left_eq box27686_27_gram441_right_eq box27686_27_gram442_checked box27686_27_gram443_checked

def box27686_27_gram439 : Tree 12 := .split 2 0xa3414371 1 7 (-84708178831133) box27686_27_gram440 box27686_27_gram441
private theorem box27686_27_gram439_checked : box27686_27_gram439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram433_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram439_run box27686_27_gram439_left_eq box27686_27_gram439_right_eq box27686_27_gram440_checked box27686_27_gram441_checked

def box27686_27_gram433 : Tree 12 := .split 3 0x43a7a471a371 3 7 (8754010218727) box27686_27_gram434 box27686_27_gram439
private theorem box27686_27_gram433_checked : box27686_27_gram433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram429_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram433_run box27686_27_gram433_left_eq box27686_27_gram433_right_eq box27686_27_gram434_checked box27686_27_gram439_checked

def box27686_27_gram429 : Tree 12 := .split 1 0x7031 1 10 (96003797649717) box27686_27_gram430 box27686_27_gram433
private theorem box27686_27_gram429_checked : box27686_27_gram429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram419_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram429_run box27686_27_gram429_left_eq box27686_27_gram429_right_eq box27686_27_gram430_checked box27686_27_gram433_checked

def box27686_27_gram419 : Tree 12 := .split 0 0x0 1 7 (-96003797649718) box27686_27_gram420 box27686_27_gram429
theorem box27686_27_gram419_checked : box27686_27_gram419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram385_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram419_run box27686_27_gram419_left_eq box27686_27_gram419_right_eq box27686_27_gram420_checked box27686_27_gram429_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
