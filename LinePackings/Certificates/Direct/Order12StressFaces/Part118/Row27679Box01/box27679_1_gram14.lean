module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box01.Bounds

/-! # Gram checks for row 27679 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram13_left.bind (run row27679Orientation.signs 3 0xb19391435431))).map Grid.toRows)
private def box27679_1_gram14_run0 : Option (Grid 12) := box27679_1_gram14_run0Rows.map Grid.ofRows
private theorem box27679_1_gram14_run0_eq : (box27679_1_gram13_left.bind (run row27679Orientation.signs 3 0xb19391435431)) = box27679_1_gram14_run0 := by decide +kernel

private theorem box27679_1_gram14_run : box27679_1_gram13_left.bind (run row27679Orientation.signs 3 0xb19391435431) = box27679_1_gram14_run0 :=
  box27679_1_gram14_run0_eq

private def box27679_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram14_run0 0 0 1 7 (-123588787758725) false).map Grid.toRows)
private def box27679_1_gram14_left : Option (Grid 12) := box27679_1_gram14_leftRows.map Grid.ofRows
private theorem box27679_1_gram14_left_eq : splitChild? row27679Orientation.signs box27679_1_gram14_run0 0 0 1 7 (-123588787758725) false = box27679_1_gram14_left := by decide +kernel

private def box27679_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram14_run0 0 0 1 7 (-123588787758725) true).map Grid.toRows)
private def box27679_1_gram14_right : Option (Grid 12) := box27679_1_gram14_rightRows.map Grid.ofRows
private theorem box27679_1_gram14_right_eq : splitChild? row27679Orientation.signs box27679_1_gram14_run0 0 0 1 7 (-123588787758725) true = box27679_1_gram14_right := by decide +kernel

private def box27679_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram14_left.bind (run row27679Orientation.signs 3 0x547182717531))).map Grid.toRows)
private def box27679_1_gram15_run0 : Option (Grid 12) := box27679_1_gram15_run0Rows.map Grid.ofRows
private theorem box27679_1_gram15_run0_eq : (box27679_1_gram14_left.bind (run row27679Orientation.signs 3 0x547182717531)) = box27679_1_gram15_run0 := by decide +kernel

private theorem box27679_1_gram15_run : box27679_1_gram14_left.bind (run row27679Orientation.signs 3 0x547182717531) = box27679_1_gram15_run0 :=
  box27679_1_gram15_run0_eq

private def box27679_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram15_run0 0 0 3 4 (143394730295796) false).map Grid.toRows)
private def box27679_1_gram15_left : Option (Grid 12) := box27679_1_gram15_leftRows.map Grid.ofRows
private theorem box27679_1_gram15_left_eq : splitChild? row27679Orientation.signs box27679_1_gram15_run0 0 0 3 4 (143394730295796) false = box27679_1_gram15_left := by decide +kernel

private def box27679_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram15_run0 0 0 3 4 (143394730295796) true).map Grid.toRows)
private def box27679_1_gram15_right : Option (Grid 12) := box27679_1_gram15_rightRows.map Grid.ofRows
private theorem box27679_1_gram15_right_eq : splitChild? row27679Orientation.signs box27679_1_gram15_run0 0 0 3 4 (143394730295796) true = box27679_1_gram15_right := by decide +kernel

private def box27679_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram15_left.bind (run row27679Orientation.signs 32 0xa175a17475a3a4535471a3212130321075baa397a387b543a132a9715471a82121303210a387a175a8212130321075baa397b543b74097402130a175b084b083914390438043327175417341704154314031))).map Grid.toRows)
private def box27679_1_gram16_run0 : Option (Grid 12) := box27679_1_gram16_run0Rows.map Grid.ofRows
private theorem box27679_1_gram16_run0_eq : (box27679_1_gram15_left.bind (run row27679Orientation.signs 32 0xa175a17475a3a4535471a3212130321075baa397a387b543a132a9715471a82121303210a387a175a8212130321075baa397b543b74097402130a175b084b083914390438043327175417341704154314031)) = box27679_1_gram16_run0 := by decide +kernel

private def box27679_1_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram16_run0.bind (run row27679Orientation.signs 9 0xa175a17475a3a4535471a3212130321075ba))).map Grid.toRows)
private def box27679_1_gram16_run32 : Option (Grid 12) := box27679_1_gram16_run32Rows.map Grid.ofRows
private theorem box27679_1_gram16_run32_eq : (box27679_1_gram16_run0.bind (run row27679Orientation.signs 9 0xa175a17475a3a4535471a3212130321075ba)) = box27679_1_gram16_run32 := by decide +kernel

private theorem box27679_1_gram16_run : box27679_1_gram15_left.bind (run row27679Orientation.signs 41 0xa175a17475a3a4535471a3212130321075baa397a387b543a132a9715471a82121303210a387a175a8212130321075baa397b543b74097402130a175b084b083914390438043327175417341704154314031) = box27679_1_gram16_run32 :=
  run_from_eq row27679Orientation.signs 32 9 0xa175a17475a3a4535471a3212130321075baa397a387b543a132a9715471a82121303210a387a175a8212130321075baa397b543b74097402130a175b084b083914390438043327175417341704154314031 box27679_1_gram16_run0_eq (box27679_1_gram16_run32_eq)

def box27679_1_gram16 : Tree 12 := .close 41 0xa175a17475a3a4535471a3212130321075baa397a387b543a132a9715471a82121303210a387a175a8212130321075baa397b543b74097402130a175b084b083914390438043327175417341704154314031
private theorem box27679_1_gram16_checked : box27679_1_gram16.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box27679_1_gram16_run (by decide +kernel)

private def box27679_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram15_right.bind (run row27679Orientation.signs 32 0x75baa3b8b5a785a7b7a5b084a854a354b054a054617376535471a0517051a34153415431b790b4909740b54075ba85a7a475a175b05454717051534150415431b790b54075bab0545471534150415431b790b54075bab584b05454715341504175ba85a7b584547175ba85a7b5845471a82175ba85a72197b584b79354719031a8219740914075ba85a72197b58475ba85a7b793b54354719031a8219740914075bab543a1725471903175baa8972197b793b543984097409140b384b084b083914390438043a072734170414031))).map Grid.toRows)
private def box27679_1_gram17_run0 : Option (Grid 12) := box27679_1_gram17_run0Rows.map Grid.ofRows
private theorem box27679_1_gram17_run0_eq : (box27679_1_gram15_right.bind (run row27679Orientation.signs 32 0x75baa3b8b5a785a7b7a5b084a854a354b054a054617376535471a0517051a34153415431b790b4909740b54075ba85a7a475a175b05454717051534150415431b790b54075bab0545471534150415431b790b54075bab584b05454715341504175ba85a7b584547175ba85a7b5845471a82175ba85a72197b584b79354719031a8219740914075ba85a72197b58475ba85a7b793b54354719031a8219740914075bab543a1725471903175baa8972197b793b543984097409140b384b084b083914390438043a072734170414031)) = box27679_1_gram17_run0 := by decide +kernel

private def box27679_1_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram17_run0.bind (run row27679Orientation.signs 32 0x75baa3b8b5a785a7b7a5b084a854a354b054a054617376535471a0517051a34153415431b790b4909740b54075ba85a7a475a175b05454717051534150415431b790b54075bab0545471534150415431b790b54075bab584b05454715341504175ba85a7b584547175ba85a7b5845471a82175ba85a72197b584b79354719031a8219740914075ba85a72197b584))).map Grid.toRows)
private def box27679_1_gram17_run32 : Option (Grid 12) := box27679_1_gram17_run32Rows.map Grid.ofRows
private theorem box27679_1_gram17_run32_eq : (box27679_1_gram17_run0.bind (run row27679Orientation.signs 32 0x75baa3b8b5a785a7b7a5b084a854a354b054a054617376535471a0517051a34153415431b790b4909740b54075ba85a7a475a175b05454717051534150415431b790b54075bab0545471534150415431b790b54075bab584b05454715341504175ba85a7b584547175ba85a7b5845471a82175ba85a72197b584b79354719031a8219740914075ba85a72197b584)) = box27679_1_gram17_run32 := by decide +kernel

private def box27679_1_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram17_run32.bind (run row27679Orientation.signs 32 0x75baa3b8b5a785a7b7a5b084a854a354b054a054617376535471a0517051a34153415431b790b4909740b54075ba85a7a475a175b05454717051534150415431b790b54075bab054547153415041))).map Grid.toRows)
private def box27679_1_gram17_run64 : Option (Grid 12) := box27679_1_gram17_run64Rows.map Grid.ofRows
private theorem box27679_1_gram17_run64_eq : (box27679_1_gram17_run32.bind (run row27679Orientation.signs 32 0x75baa3b8b5a785a7b7a5b084a854a354b054a054617376535471a0517051a34153415431b790b4909740b54075ba85a7a475a175b05454717051534150415431b790b54075bab054547153415041)) = box27679_1_gram17_run64 := by decide +kernel

private def box27679_1_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram17_run64.bind (run row27679Orientation.signs 7 0x75baa3b8b5a785a7b7a5b084a854))).map Grid.toRows)
private def box27679_1_gram17_run96 : Option (Grid 12) := box27679_1_gram17_run96Rows.map Grid.ofRows
private theorem box27679_1_gram17_run96_eq : (box27679_1_gram17_run64.bind (run row27679Orientation.signs 7 0x75baa3b8b5a785a7b7a5b084a854)) = box27679_1_gram17_run96 := by decide +kernel

private theorem box27679_1_gram17_run : box27679_1_gram15_right.bind (run row27679Orientation.signs 103 0x75baa3b8b5a785a7b7a5b084a854a354b054a054617376535471a0517051a34153415431b790b4909740b54075ba85a7a475a175b05454717051534150415431b790b54075bab0545471534150415431b790b54075bab584b05454715341504175ba85a7b584547175ba85a7b5845471a82175ba85a72197b584b79354719031a8219740914075ba85a72197b58475ba85a7b793b54354719031a8219740914075bab543a1725471903175baa8972197b793b543984097409140b384b084b083914390438043a072734170414031) = box27679_1_gram17_run96 :=
  run_from_eq row27679Orientation.signs 32 71 0x75baa3b8b5a785a7b7a5b084a854a354b054a054617376535471a0517051a34153415431b790b4909740b54075ba85a7a475a175b05454717051534150415431b790b54075bab0545471534150415431b790b54075bab584b05454715341504175ba85a7b584547175ba85a7b5845471a82175ba85a72197b584b79354719031a8219740914075ba85a72197b58475ba85a7b793b54354719031a8219740914075bab543a1725471903175baa8972197b793b543984097409140b384b084b083914390438043a072734170414031 box27679_1_gram17_run0_eq (run_from_eq row27679Orientation.signs 32 39 0x75baa3b8b5a785a7b7a5b084a854a354b054a054617376535471a0517051a34153415431b790b4909740b54075ba85a7a475a175b05454717051534150415431b790b54075bab0545471534150415431b790b54075bab584b05454715341504175ba85a7b584547175ba85a7b5845471a82175ba85a72197b584b79354719031a8219740914075ba85a72197b584 box27679_1_gram17_run32_eq (run_from_eq row27679Orientation.signs 32 7 0x75baa3b8b5a785a7b7a5b084a854a354b054a054617376535471a0517051a34153415431b790b4909740b54075ba85a7a475a175b05454717051534150415431b790b54075bab054547153415041 box27679_1_gram17_run64_eq (box27679_1_gram17_run96_eq)))

private def box27679_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram17_run96 0 0 1 7 (-134479593111634) false).map Grid.toRows)
private def box27679_1_gram17_left : Option (Grid 12) := box27679_1_gram17_leftRows.map Grid.ofRows
private theorem box27679_1_gram17_left_eq : splitChild? row27679Orientation.signs box27679_1_gram17_run96 0 0 1 7 (-134479593111634) false = box27679_1_gram17_left := by decide +kernel

private def box27679_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram17_run96 0 0 1 7 (-134479593111634) true).map Grid.toRows)
private def box27679_1_gram17_right : Option (Grid 12) := box27679_1_gram17_rightRows.map Grid.ofRows
private theorem box27679_1_gram17_right_eq : splitChild? row27679Orientation.signs box27679_1_gram17_run96 0 0 1 7 (-134479593111634) true = box27679_1_gram17_right := by decide +kernel

private def box27679_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram17_left.bind (run row27679Orientation.signs 5 0xb4a5a475b58454717531))).map Grid.toRows)
private def box27679_1_gram18_run0 : Option (Grid 12) := box27679_1_gram18_run0Rows.map Grid.ofRows
private theorem box27679_1_gram18_run0_eq : (box27679_1_gram17_left.bind (run row27679Orientation.signs 5 0xb4a5a475b58454717531)) = box27679_1_gram18_run0 := by decide +kernel

private theorem box27679_1_gram18_run : box27679_1_gram17_left.bind (run row27679Orientation.signs 5 0xb4a5a475b58454717531) = box27679_1_gram18_run0 :=
  box27679_1_gram18_run0_eq

def box27679_1_gram18 : Tree 12 := .close 5 0xb4a5a475b58454717531
private theorem box27679_1_gram18_checked : box27679_1_gram18.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box27679_1_gram18_run (by decide +kernel)

private def box27679_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram17_right.bind (run row27679Orientation.signs 32 0xb0a4b084a074a05480735073706254715371735175315431a4b0b49075bab5a7a4756094b584b084b054a054a073907380735073765364535471537173517051734153417041504164315431a4b0b790b490a4709740))).map Grid.toRows)
private def box27679_1_gram19_run0 : Option (Grid 12) := box27679_1_gram19_run0Rows.map Grid.ofRows
private theorem box27679_1_gram19_run0_eq : (box27679_1_gram17_right.bind (run row27679Orientation.signs 32 0xb0a4b084a074a05480735073706254715371735175315431a4b0b49075bab5a7a4756094b584b084b054a054a073907380735073765364535471537173517051734153417041504164315431a4b0b790b490a4709740)) = box27679_1_gram19_run0 := by decide +kernel

private def box27679_1_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram19_run0.bind (run row27679Orientation.signs 11 0xb0a4b084a074a0548073507370625471537173517531))).map Grid.toRows)
private def box27679_1_gram19_run32 : Option (Grid 12) := box27679_1_gram19_run32Rows.map Grid.ofRows
private theorem box27679_1_gram19_run32_eq : (box27679_1_gram19_run0.bind (run row27679Orientation.signs 11 0xb0a4b084a074a0548073507370625471537173517531)) = box27679_1_gram19_run32 := by decide +kernel

private theorem box27679_1_gram19_run : box27679_1_gram17_right.bind (run row27679Orientation.signs 43 0xb0a4b084a074a05480735073706254715371735175315431a4b0b49075bab5a7a4756094b584b084b054a054a073907380735073765364535471537173517051734153417041504164315431a4b0b790b490a4709740) = box27679_1_gram19_run32 :=
  run_from_eq row27679Orientation.signs 32 11 0xb0a4b084a074a05480735073706254715371735175315431a4b0b49075bab5a7a4756094b584b084b054a054a073907380735073765364535471537173517051734153417041504164315431a4b0b790b490a4709740 box27679_1_gram19_run0_eq (box27679_1_gram19_run32_eq)

def box27679_1_gram19 : Tree 12 := .close 43 0xb0a4b084a074a05480735073706254715371735175315431a4b0b49075bab5a7a4756094b584b084b054a054a073907380735073765364535471537173517051734153417041504164315431a4b0b790b490a4709740
private theorem box27679_1_gram19_checked : box27679_1_gram19.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram17_right = true :=
  Tree.checkToFrom_close_eq box27679_1_gram19_run (by decide +kernel)

def box27679_1_gram17 : Tree 12 := .split 103 0x75baa3b8b5a785a7b7a5b084a854a354b054a054617376535471a0517051a34153415431b790b4909740b54075ba85a7a475a175b05454717051534150415431b790b54075bab0545471534150415431b790b54075bab584b05454715341504175ba85a7b584547175ba85a7b5845471a82175ba85a72197b584b79354719031a8219740914075ba85a72197b58475ba85a7b793b54354719031a8219740914075bab543a1725471903175baa8972197b793b543984097409140b384b084b083914390438043a072734170414031 1 7 (-134479593111634) box27679_1_gram18 box27679_1_gram19
private theorem box27679_1_gram17_checked : box27679_1_gram17.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram15_right = true :=
  Tree.checkToFrom_split_eq box27679_1_gram17_run box27679_1_gram17_left_eq box27679_1_gram17_right_eq box27679_1_gram18_checked box27679_1_gram19_checked

def box27679_1_gram15 : Tree 12 := .split 3 0x547182717531 3 4 (143394730295796) box27679_1_gram16 box27679_1_gram17
private theorem box27679_1_gram15_checked : box27679_1_gram15.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box27679_1_gram15_run box27679_1_gram15_left_eq box27679_1_gram15_right_eq box27679_1_gram16_checked box27679_1_gram17_checked

private theorem box27679_1_gram20_run : box27679_1_gram14_right.bind (run row27679Orientation.signs 0 0x0) = box27679_1_gram14_right :=
  run_from_zero row27679Orientation.signs 0 box27679_1_gram14_right

private def box27679_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram14_right 0 0 3 4 (143394730295796) false).map Grid.toRows)
private def box27679_1_gram20_left : Option (Grid 12) := box27679_1_gram20_leftRows.map Grid.ofRows
private theorem box27679_1_gram20_left_eq : splitChild? row27679Orientation.signs box27679_1_gram14_right 0 0 3 4 (143394730295796) false = box27679_1_gram20_left := by decide +kernel

private def box27679_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram14_right 0 0 3 4 (143394730295796) true).map Grid.toRows)
private def box27679_1_gram20_right : Option (Grid 12) := box27679_1_gram20_rightRows.map Grid.ofRows
private theorem box27679_1_gram20_right_eq : splitChild? row27679Orientation.signs box27679_1_gram14_right 0 0 3 4 (143394730295796) true = box27679_1_gram20_right := by decide +kernel

private def box27679_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram20_left.bind (run row27679Orientation.signs 8 0xb0839843914390438043754154314031))).map Grid.toRows)
private def box27679_1_gram21_run0 : Option (Grid 12) := box27679_1_gram21_run0Rows.map Grid.ofRows
private theorem box27679_1_gram21_run0_eq : (box27679_1_gram20_left.bind (run row27679Orientation.signs 8 0xb0839843914390438043754154314031)) = box27679_1_gram21_run0 := by decide +kernel

private theorem box27679_1_gram21_run : box27679_1_gram20_left.bind (run row27679Orientation.signs 8 0xb0839843914390438043754154314031) = box27679_1_gram21_run0 :=
  box27679_1_gram21_run0_eq

private def box27679_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram21_run0 0 0 1 7 (-112697982405817) false).map Grid.toRows)
private def box27679_1_gram21_left : Option (Grid 12) := box27679_1_gram21_leftRows.map Grid.ofRows
private theorem box27679_1_gram21_left_eq : splitChild? row27679Orientation.signs box27679_1_gram21_run0 0 0 1 7 (-112697982405817) false = box27679_1_gram21_left := by decide +kernel

private def box27679_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram21_run0 0 0 1 7 (-112697982405817) true).map Grid.toRows)
private def box27679_1_gram21_right : Option (Grid 12) := box27679_1_gram21_rightRows.map Grid.ofRows
private theorem box27679_1_gram21_right_eq : splitChild? row27679Orientation.signs box27679_1_gram21_run0 0 0 1 7 (-112697982405817) true = box27679_1_gram21_right := by decide +kernel

private def box27679_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram21_left.bind (run row27679Orientation.signs 29 0xa175a17475a3a453547175baa387b584b781847154718531a8212130321085a7a897a397b1848193987398409740213080733271754173417041))).map Grid.toRows)
private def box27679_1_gram22_run0 : Option (Grid 12) := box27679_1_gram22_run0Rows.map Grid.ofRows
private theorem box27679_1_gram22_run0_eq : (box27679_1_gram21_left.bind (run row27679Orientation.signs 29 0xa175a17475a3a453547175baa387b584b781847154718531a8212130321085a7a897a397b1848193987398409740213080733271754173417041)) = box27679_1_gram22_run0 := by decide +kernel

private theorem box27679_1_gram22_run : box27679_1_gram21_left.bind (run row27679Orientation.signs 29 0xa175a17475a3a453547175baa387b584b781847154718531a8212130321085a7a897a397b1848193987398409740213080733271754173417041) = box27679_1_gram22_run0 :=
  box27679_1_gram22_run0_eq

def box27679_1_gram22 : Tree 12 := .close 29 0xa175a17475a3a453547175baa387b584b781847154718531a8212130321085a7a897a397b1848193987398409740213080733271754173417041
private theorem box27679_1_gram22_checked : box27679_1_gram22.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box27679_1_gram22_run (by decide +kernel)

private def box27679_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram21_right.bind (run row27679Orientation.signs 32 0xa38773a5a375a35475a3a471a3415341a821a175a17475a38273a45354715341321075bab540a473547175baa387b781b5402130a897a397b184b0848471547181939873504198409740807375635471327173417041))).map Grid.toRows)
private def box27679_1_gram23_run0 : Option (Grid 12) := box27679_1_gram23_run0Rows.map Grid.ofRows
private theorem box27679_1_gram23_run0_eq : (box27679_1_gram21_right.bind (run row27679Orientation.signs 32 0xa38773a5a375a35475a3a471a3415341a821a175a17475a38273a45354715341321075bab540a473547175baa387b781b5402130a897a397b184b0848471547181939873504198409740807375635471327173417041)) = box27679_1_gram23_run0 := by decide +kernel

private def box27679_1_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram23_run0.bind (run row27679Orientation.signs 11 0xa38773a5a375a35475a3a471a3415341a821a175a174))).map Grid.toRows)
private def box27679_1_gram23_run32 : Option (Grid 12) := box27679_1_gram23_run32Rows.map Grid.ofRows
private theorem box27679_1_gram23_run32_eq : (box27679_1_gram23_run0.bind (run row27679Orientation.signs 11 0xa38773a5a375a35475a3a471a3415341a821a175a174)) = box27679_1_gram23_run32 := by decide +kernel

private theorem box27679_1_gram23_run : box27679_1_gram21_right.bind (run row27679Orientation.signs 43 0xa38773a5a375a35475a3a471a3415341a821a175a17475a38273a45354715341321075bab540a473547175baa387b781b5402130a897a397b184b0848471547181939873504198409740807375635471327173417041) = box27679_1_gram23_run32 :=
  run_from_eq row27679Orientation.signs 32 11 0xa38773a5a375a35475a3a471a3415341a821a175a17475a38273a45354715341321075bab540a473547175baa387b781b5402130a897a397b184b0848471547181939873504198409740807375635471327173417041 box27679_1_gram23_run0_eq (box27679_1_gram23_run32_eq)

def box27679_1_gram23 : Tree 12 := .close 43 0xa38773a5a375a35475a3a471a3415341a821a175a17475a38273a45354715341321075bab540a473547175baa387b781b5402130a897a397b184b0848471547181939873504198409740807375635471327173417041
private theorem box27679_1_gram23_checked : box27679_1_gram23.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box27679_1_gram23_run (by decide +kernel)

def box27679_1_gram21 : Tree 12 := .split 8 0xb0839843914390438043754154314031 1 7 (-112697982405817) box27679_1_gram22 box27679_1_gram23
private theorem box27679_1_gram21_checked : box27679_1_gram21.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram20_left = true :=
  Tree.checkToFrom_split_eq box27679_1_gram21_run box27679_1_gram21_left_eq box27679_1_gram21_right_eq box27679_1_gram22_checked box27679_1_gram23_checked

private def box27679_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram20_right.bind (run row27679Orientation.signs 3 0xb38490434031))).map Grid.toRows)
private def box27679_1_gram24_run0 : Option (Grid 12) := box27679_1_gram24_run0Rows.map Grid.ofRows
private theorem box27679_1_gram24_run0_eq : (box27679_1_gram20_right.bind (run row27679Orientation.signs 3 0xb38490434031)) = box27679_1_gram24_run0 := by decide +kernel

private theorem box27679_1_gram24_run : box27679_1_gram20_right.bind (run row27679Orientation.signs 3 0xb38490434031) = box27679_1_gram24_run0 :=
  box27679_1_gram24_run0_eq

private def box27679_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram24_run0 0 0 1 7 (-112697982405817) false).map Grid.toRows)
private def box27679_1_gram24_left : Option (Grid 12) := box27679_1_gram24_leftRows.map Grid.ofRows
private theorem box27679_1_gram24_left_eq : splitChild? row27679Orientation.signs box27679_1_gram24_run0 0 0 1 7 (-112697982405817) false = box27679_1_gram24_left := by decide +kernel

private def box27679_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram24_run0 0 0 1 7 (-112697982405817) true).map Grid.toRows)
private def box27679_1_gram24_right : Option (Grid 12) := box27679_1_gram24_rightRows.map Grid.ofRows
private theorem box27679_1_gram24_right_eq : splitChild? row27679Orientation.signs box27679_1_gram24_run0 0 0 1 7 (-112697982405817) true = box27679_1_gram24_right := by decide +kernel

private def box27679_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram24_left.bind (run row27679Orientation.signs 9 0xa89754713270984097408073756373417041))).map Grid.toRows)
private def box27679_1_gram25_run0 : Option (Grid 12) := box27679_1_gram25_run0Rows.map Grid.ofRows
private theorem box27679_1_gram25_run0_eq : (box27679_1_gram24_left.bind (run row27679Orientation.signs 9 0xa89754713270984097408073756373417041)) = box27679_1_gram25_run0 := by decide +kernel

private theorem box27679_1_gram25_run : box27679_1_gram24_left.bind (run row27679Orientation.signs 9 0xa89754713270984097408073756373417041) = box27679_1_gram25_run0 :=
  box27679_1_gram25_run0_eq

private def box27679_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram25_run0 0 0 3 4 (153583401071893) false).map Grid.toRows)
private def box27679_1_gram25_left : Option (Grid 12) := box27679_1_gram25_leftRows.map Grid.ofRows
private theorem box27679_1_gram25_left_eq : splitChild? row27679Orientation.signs box27679_1_gram25_run0 0 0 3 4 (153583401071893) false = box27679_1_gram25_left := by decide +kernel

private def box27679_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram25_run0 0 0 3 4 (153583401071893) true).map Grid.toRows)
private def box27679_1_gram25_right : Option (Grid 12) := box27679_1_gram25_rightRows.map Grid.ofRows
private theorem box27679_1_gram25_right_eq : splitChild? row27679Orientation.signs box27679_1_gram25_run0 0 0 3 4 (153583401071893) true = box27679_1_gram25_right := by decide +kernel

private def box27679_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram25_left.bind (run row27679Orientation.signs 32 0xb197b7a5b1a5a175b584a17475a38573a4538471547153718531a321b49075ba85a7a897a397a387a175b08475a3b7938493819398732173a132a971a821327098409740b540813075baa397a387b084b793b0838273217380739843b5439143904380433271754173417041504154314031))).map Grid.toRows)
private def box27679_1_gram26_run0 : Option (Grid 12) := box27679_1_gram26_run0Rows.map Grid.ofRows
private theorem box27679_1_gram26_run0_eq : (box27679_1_gram25_left.bind (run row27679Orientation.signs 32 0xb197b7a5b1a5a175b584a17475a38573a4538471547153718531a321b49075ba85a7a897a397a387a175b08475a3b7938493819398732173a132a971a821327098409740b540813075baa397a387b084b793b0838273217380739843b5439143904380433271754173417041504154314031)) = box27679_1_gram26_run0 := by decide +kernel

private def box27679_1_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram26_run0.bind (run row27679Orientation.signs 25 0xb197b7a5b1a5a175b584a17475a38573a4538471547153718531a321b49075ba85a7a897a397a387a175b08475a3b7938493))).map Grid.toRows)
private def box27679_1_gram26_run32 : Option (Grid 12) := box27679_1_gram26_run32Rows.map Grid.ofRows
private theorem box27679_1_gram26_run32_eq : (box27679_1_gram26_run0.bind (run row27679Orientation.signs 25 0xb197b7a5b1a5a175b584a17475a38573a4538471547153718531a321b49075ba85a7a897a397a387a175b08475a3b7938493)) = box27679_1_gram26_run32 := by decide +kernel

private theorem box27679_1_gram26_run : box27679_1_gram25_left.bind (run row27679Orientation.signs 57 0xb197b7a5b1a5a175b584a17475a38573a4538471547153718531a321b49075ba85a7a897a397a387a175b08475a3b7938493819398732173a132a971a821327098409740b540813075baa397a387b084b793b0838273217380739843b5439143904380433271754173417041504154314031) = box27679_1_gram26_run32 :=
  run_from_eq row27679Orientation.signs 32 25 0xb197b7a5b1a5a175b584a17475a38573a4538471547153718531a321b49075ba85a7a897a397a387a175b08475a3b7938493819398732173a132a971a821327098409740b540813075baa397a387b084b793b0838273217380739843b5439143904380433271754173417041504154314031 box27679_1_gram26_run0_eq (box27679_1_gram26_run32_eq)

def box27679_1_gram26 : Tree 12 := .close 57 0xb197b7a5b1a5a175b584a17475a38573a4538471547153718531a321b49075ba85a7a897a397a387a175b08475a3b7938493819398732173a132a971a821327098409740b540813075baa397a387b084b793b0838273217380739843b5439143904380433271754173417041504154314031
private theorem box27679_1_gram26_checked : box27679_1_gram26.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram25_left = true :=
  Tree.checkToFrom_close_eq box27679_1_gram26_run (by decide +kernel)

private def box27679_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram25_right.bind (run row27679Orientation.signs 32 0xb1a2a152a2b1b291b281b1902190b1a7b29652969276b7a5a1752174b0545273756376537632957154715371b54075ba63974297b084b7937563b543504376325471b490b290927032709740914075bab384b084b793b0838073b543914390438043734170414031))).map Grid.toRows)
private def box27679_1_gram27_run0 : Option (Grid 12) := box27679_1_gram27_run0Rows.map Grid.ofRows
private theorem box27679_1_gram27_run0_eq : (box27679_1_gram25_right.bind (run row27679Orientation.signs 32 0xb1a2a152a2b1b291b281b1902190b1a7b29652969276b7a5a1752174b0545273756376537632957154715371b54075ba63974297b084b7937563b543504376325471b490b290927032709740914075bab384b084b793b0838073b543914390438043734170414031)) = box27679_1_gram27_run0 := by decide +kernel

private def box27679_1_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram27_run0.bind (run row27679Orientation.signs 20 0xb1a2a152a2b1b291b281b1902190b1a7b29652969276b7a5a1752174b05452737563765376329571))).map Grid.toRows)
private def box27679_1_gram27_run32 : Option (Grid 12) := box27679_1_gram27_run32Rows.map Grid.ofRows
private theorem box27679_1_gram27_run32_eq : (box27679_1_gram27_run0.bind (run row27679Orientation.signs 20 0xb1a2a152a2b1b291b281b1902190b1a7b29652969276b7a5a1752174b05452737563765376329571)) = box27679_1_gram27_run32 := by decide +kernel

private theorem box27679_1_gram27_run : box27679_1_gram25_right.bind (run row27679Orientation.signs 52 0xb1a2a152a2b1b291b281b1902190b1a7b29652969276b7a5a1752174b0545273756376537632957154715371b54075ba63974297b084b7937563b543504376325471b490b290927032709740914075bab384b084b793b0838073b543914390438043734170414031) = box27679_1_gram27_run32 :=
  run_from_eq row27679Orientation.signs 32 20 0xb1a2a152a2b1b291b281b1902190b1a7b29652969276b7a5a1752174b0545273756376537632957154715371b54075ba63974297b084b7937563b543504376325471b490b290927032709740914075bab384b084b793b0838073b543914390438043734170414031 box27679_1_gram27_run0_eq (box27679_1_gram27_run32_eq)

def box27679_1_gram27 : Tree 12 := .close 52 0xb1a2a152a2b1b291b281b1902190b1a7b29652969276b7a5a1752174b0545273756376537632957154715371b54075ba63974297b084b7937563b543504376325471b490b290927032709740914075bab384b084b793b0838073b543914390438043734170414031
private theorem box27679_1_gram27_checked : box27679_1_gram27.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box27679_1_gram27_run (by decide +kernel)

def box27679_1_gram25 : Tree 12 := .split 9 0xa89754713270984097408073756373417041 3 4 (153583401071893) box27679_1_gram26 box27679_1_gram27
private theorem box27679_1_gram25_checked : box27679_1_gram25.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram24_left = true :=
  Tree.checkToFrom_split_eq box27679_1_gram25_run box27679_1_gram25_left_eq box27679_1_gram25_right_eq box27679_1_gram26_checked box27679_1_gram27_checked

private def box27679_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram24_right.bind (run row27679Orientation.signs 9 0xa89732709840974080737653547173417041))).map Grid.toRows)
private def box27679_1_gram28_run0 : Option (Grid 12) := box27679_1_gram28_run0Rows.map Grid.ofRows
private theorem box27679_1_gram28_run0_eq : (box27679_1_gram24_right.bind (run row27679Orientation.signs 9 0xa89732709840974080737653547173417041)) = box27679_1_gram28_run0 := by decide +kernel

private theorem box27679_1_gram28_run : box27679_1_gram24_right.bind (run row27679Orientation.signs 9 0xa89732709840974080737653547173417041) = box27679_1_gram28_run0 :=
  box27679_1_gram28_run0_eq

private def box27679_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram28_run0 0 0 3 4 (153583401071893) false).map Grid.toRows)
private def box27679_1_gram28_left : Option (Grid 12) := box27679_1_gram28_leftRows.map Grid.ofRows
private theorem box27679_1_gram28_left_eq : splitChild? row27679Orientation.signs box27679_1_gram28_run0 0 0 3 4 (153583401071893) false = box27679_1_gram28_left := by decide +kernel

private def box27679_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram28_run0 0 0 3 4 (153583401071893) true).map Grid.toRows)
private def box27679_1_gram28_right : Option (Grid 12) := box27679_1_gram28_rightRows.map Grid.ofRows
private theorem box27679_1_gram28_right_eq : splitChild? row27679Orientation.signs box27679_1_gram28_run0 0 0 3 4 (153583401071893) true = box27679_1_gram28_right := by decide +kernel

private def box27679_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram28_left.bind (run row27679Orientation.signs 32 0x217676a561a521a5a675a175a17475a3a673a273527375635263a653a45376325471a3715371a3416397a387a187a17575a375637632a132a82175baa3976397a387b79381939873827321737632a82132709840974082738173217380739843b543914390437341704154314031))).map Grid.toRows)
private def box27679_1_gram29_run0 : Option (Grid 12) := box27679_1_gram29_run0Rows.map Grid.ofRows
private theorem box27679_1_gram29_run0_eq : (box27679_1_gram28_left.bind (run row27679Orientation.signs 32 0x217676a561a521a5a675a175a17475a3a673a273527375635263a653a45376325471a3715371a3416397a387a187a17575a375637632a132a82175baa3976397a387b79381939873827321737632a82132709840974082738173217380739843b543914390437341704154314031)) = box27679_1_gram29_run0 := by decide +kernel

private def box27679_1_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram29_run0.bind (run row27679Orientation.signs 23 0x217676a561a521a5a675a175a17475a3a673a273527375635263a653a45376325471a3715371a3416397a387a187))).map Grid.toRows)
private def box27679_1_gram29_run32 : Option (Grid 12) := box27679_1_gram29_run32Rows.map Grid.ofRows
private theorem box27679_1_gram29_run32_eq : (box27679_1_gram29_run0.bind (run row27679Orientation.signs 23 0x217676a561a521a5a675a175a17475a3a673a273527375635263a653a45376325471a3715371a3416397a387a187)) = box27679_1_gram29_run32 := by decide +kernel

private theorem box27679_1_gram29_run : box27679_1_gram28_left.bind (run row27679Orientation.signs 55 0x217676a561a521a5a675a175a17475a3a673a273527375635263a653a45376325471a3715371a3416397a387a187a17575a375637632a132a82175baa3976397a387b79381939873827321737632a82132709840974082738173217380739843b543914390437341704154314031) = box27679_1_gram29_run32 :=
  run_from_eq row27679Orientation.signs 32 23 0x217676a561a521a5a675a175a17475a3a673a273527375635263a653a45376325471a3715371a3416397a387a187a17575a375637632a132a82175baa3976397a387b79381939873827321737632a82132709840974082738173217380739843b543914390437341704154314031 box27679_1_gram29_run0_eq (box27679_1_gram29_run32_eq)

def box27679_1_gram29 : Tree 12 := .close 55 0x217676a561a521a5a675a175a17475a3a673a273527375635263a653a45376325471a3715371a3416397a387a187a17575a375637632a132a82175baa3976397a387b79381939873827321737632a82132709840974082738173217380739843b543914390437341704154314031
private theorem box27679_1_gram29_checked : box27679_1_gram29.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram28_left = true :=
  Tree.checkToFrom_close_eq box27679_1_gram29_run (by decide +kernel)

private def box27679_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram28_right.bind (run row27679Orientation.signs 30 0x716575a3a352a3216197a387a17575a3756352637632a132a82175baa3976397b79382732173b543763232709740a387b38491439043734170414031))).map Grid.toRows)
private def box27679_1_gram30_run0 : Option (Grid 12) := box27679_1_gram30_run0Rows.map Grid.ofRows
private theorem box27679_1_gram30_run0_eq : (box27679_1_gram28_right.bind (run row27679Orientation.signs 30 0x716575a3a352a3216197a387a17575a3756352637632a132a82175baa3976397b79382732173b543763232709740a387b38491439043734170414031)) = box27679_1_gram30_run0 := by decide +kernel

private theorem box27679_1_gram30_run : box27679_1_gram28_right.bind (run row27679Orientation.signs 30 0x716575a3a352a3216197a387a17575a3756352637632a132a82175baa3976397b79382732173b543763232709740a387b38491439043734170414031) = box27679_1_gram30_run0 :=
  box27679_1_gram30_run0_eq

def box27679_1_gram30 : Tree 12 := .close 30 0x716575a3a352a3216197a387a17575a3756352637632a132a82175baa3976397b79382732173b543763232709740a387b38491439043734170414031
private theorem box27679_1_gram30_checked : box27679_1_gram30.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram28_right = true :=
  Tree.checkToFrom_close_eq box27679_1_gram30_run (by decide +kernel)

def box27679_1_gram28 : Tree 12 := .split 9 0xa89732709840974080737653547173417041 3 4 (153583401071893) box27679_1_gram29 box27679_1_gram30
private theorem box27679_1_gram28_checked : box27679_1_gram28.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram24_right = true :=
  Tree.checkToFrom_split_eq box27679_1_gram28_run box27679_1_gram28_left_eq box27679_1_gram28_right_eq box27679_1_gram29_checked box27679_1_gram30_checked

def box27679_1_gram24 : Tree 12 := .split 3 0xb38490434031 1 7 (-112697982405817) box27679_1_gram25 box27679_1_gram28
private theorem box27679_1_gram24_checked : box27679_1_gram24.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram20_right = true :=
  Tree.checkToFrom_split_eq box27679_1_gram24_run box27679_1_gram24_left_eq box27679_1_gram24_right_eq box27679_1_gram25_checked box27679_1_gram28_checked

def box27679_1_gram20 : Tree 12 := .split 0 0x0 3 4 (143394730295796) box27679_1_gram21 box27679_1_gram24
private theorem box27679_1_gram20_checked : box27679_1_gram20.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box27679_1_gram20_run box27679_1_gram20_left_eq box27679_1_gram20_right_eq box27679_1_gram21_checked box27679_1_gram24_checked

def box27679_1_gram14 : Tree 12 := .split 3 0xb19391435431 1 7 (-123588787758725) box27679_1_gram15 box27679_1_gram20
theorem box27679_1_gram14_checked : box27679_1_gram14.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram13_left = true :=
  Tree.checkToFrom_split_eq box27679_1_gram14_run box27679_1_gram14_left_eq box27679_1_gram14_right_eq box27679_1_gram15_checked box27679_1_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
