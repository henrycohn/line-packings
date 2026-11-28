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
private def box27686_30_gram1735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1734_left.bind (run row27686Orientation.signs 3 0x321021303271))).map Grid.toRows)
private def box27686_30_gram1735_run0 : Option (Grid 12) := box27686_30_gram1735_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1735_run0_eq : (box27686_30_gram1734_left.bind (run row27686Orientation.signs 3 0x321021303271)) = box27686_30_gram1735_run0 := by decide +kernel

private theorem box27686_30_gram1735_run : box27686_30_gram1734_left.bind (run row27686Orientation.signs 3 0x321021303271) = box27686_30_gram1735_run0 :=
  box27686_30_gram1735_run0_eq

private def box27686_30_gram1735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1735_run0 0 0 3 7 (92198149702507) false).map Grid.toRows)
private def box27686_30_gram1735_left : Option (Grid 12) := box27686_30_gram1735_leftRows.map Grid.ofRows
private theorem box27686_30_gram1735_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1735_run0 0 0 3 7 (92198149702507) false = box27686_30_gram1735_left := by decide +kernel

private def box27686_30_gram1735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1735_run0 0 0 3 7 (92198149702507) true).map Grid.toRows)
private def box27686_30_gram1735_right : Option (Grid 12) := box27686_30_gram1735_rightRows.map Grid.ofRows
private theorem box27686_30_gram1735_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1735_run0 0 0 3 7 (92198149702507) true = box27686_30_gram1735_right := by decide +kernel

private theorem box27686_30_gram1736_run : box27686_30_gram1735_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1735_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1735_left

private def box27686_30_gram1736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1735_left 0 0 1 10 (97240534856990) false).map Grid.toRows)
private def box27686_30_gram1736_left : Option (Grid 12) := box27686_30_gram1736_leftRows.map Grid.ofRows
private theorem box27686_30_gram1736_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1735_left 0 0 1 10 (97240534856990) false = box27686_30_gram1736_left := by decide +kernel

private def box27686_30_gram1736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1735_left 0 0 1 10 (97240534856990) true).map Grid.toRows)
private def box27686_30_gram1736_right : Option (Grid 12) := box27686_30_gram1736_rightRows.map Grid.ofRows
private theorem box27686_30_gram1736_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1735_left 0 0 1 10 (97240534856990) true = box27686_30_gram1736_right := by decide +kernel

private theorem box27686_30_gram1737_run : box27686_30_gram1736_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1736_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1736_left

private def box27686_30_gram1737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1736_left 0 0 1 7 (-95592057053141) false).map Grid.toRows)
private def box27686_30_gram1737_left : Option (Grid 12) := box27686_30_gram1737_leftRows.map Grid.ofRows
private theorem box27686_30_gram1737_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1736_left 0 0 1 7 (-95592057053141) false = box27686_30_gram1737_left := by decide +kernel

private def box27686_30_gram1737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1736_left 0 0 1 7 (-95592057053141) true).map Grid.toRows)
private def box27686_30_gram1737_right : Option (Grid 12) := box27686_30_gram1737_rightRows.map Grid.ofRows
private theorem box27686_30_gram1737_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1736_left 0 0 1 7 (-95592057053141) true = box27686_30_gram1737_right := by decide +kernel

private def box27686_30_gram1738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1737_left.bind (run row27686Orientation.signs 20 0x87a3a3213210a2712130321021303210213032102130a051a941a273504354a1a471a37143713271))).map Grid.toRows)
private def box27686_30_gram1738_run0 : Option (Grid 12) := box27686_30_gram1738_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1738_run0_eq : (box27686_30_gram1737_left.bind (run row27686Orientation.signs 20 0x87a3a3213210a2712130321021303210213032102130a051a941a273504354a1a471a37143713271)) = box27686_30_gram1738_run0 := by decide +kernel

private theorem box27686_30_gram1738_run : box27686_30_gram1737_left.bind (run row27686Orientation.signs 20 0x87a3a3213210a2712130321021303210213032102130a051a941a273504354a1a471a37143713271) = box27686_30_gram1738_run0 :=
  box27686_30_gram1738_run0_eq

private def box27686_30_gram1738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1738_run0 0 0 3 7 (80466550703160) false).map Grid.toRows)
private def box27686_30_gram1738_left : Option (Grid 12) := box27686_30_gram1738_leftRows.map Grid.ofRows
private theorem box27686_30_gram1738_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1738_run0 0 0 3 7 (80466550703160) false = box27686_30_gram1738_left := by decide +kernel

private def box27686_30_gram1738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1738_run0 0 0 3 7 (80466550703160) true).map Grid.toRows)
private def box27686_30_gram1738_right : Option (Grid 12) := box27686_30_gram1738_rightRows.map Grid.ofRows
private theorem box27686_30_gram1738_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1738_run0 0 0 3 7 (80466550703160) true = box27686_30_gram1738_right := by decide +kernel

private def box27686_30_gram1739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1738_left.bind (run row27686Orientation.signs 16 0x9174978387a198a087a0a9838073873282a1a940983082739173a07380737031))).map Grid.toRows)
private def box27686_30_gram1739_run0 : Option (Grid 12) := box27686_30_gram1739_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1739_run0_eq : (box27686_30_gram1738_left.bind (run row27686Orientation.signs 16 0x9174978387a198a087a0a9838073873282a1a940983082739173a07380737031)) = box27686_30_gram1739_run0 := by decide +kernel

private theorem box27686_30_gram1739_run : box27686_30_gram1738_left.bind (run row27686Orientation.signs 16 0x9174978387a198a087a0a9838073873282a1a940983082739173a07380737031) = box27686_30_gram1739_run0 :=
  box27686_30_gram1739_run0_eq

def box27686_30_gram1739 : Tree 12 := .close 16 0x9174978387a198a087a0a9838073873282a1a940983082739173a07380737031
private theorem box27686_30_gram1739_checked : box27686_30_gram1739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1738_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1739_run (by decide +kernel)

private def box27686_30_gram1740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1738_right.bind (run row27686Orientation.signs 27 0x984384a28472437282a1a281a4714371a27142714231732198a087a0a9409830823021303210a9832173a07380737132703232718731))).map Grid.toRows)
private def box27686_30_gram1740_run0 : Option (Grid 12) := box27686_30_gram1740_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1740_run0_eq : (box27686_30_gram1738_right.bind (run row27686Orientation.signs 27 0x984384a28472437282a1a281a4714371a27142714231732198a087a0a9409830823021303210a9832173a07380737132703232718731)) = box27686_30_gram1740_run0 := by decide +kernel

private theorem box27686_30_gram1740_run : box27686_30_gram1738_right.bind (run row27686Orientation.signs 27 0x984384a28472437282a1a281a4714371a27142714231732198a087a0a9409830823021303210a9832173a07380737132703232718731) = box27686_30_gram1740_run0 :=
  box27686_30_gram1740_run0_eq

def box27686_30_gram1740 : Tree 12 := .close 27 0x984384a28472437282a1a281a4714371a27142714231732198a087a0a9409830823021303210a9832173a07380737132703232718731
private theorem box27686_30_gram1740_checked : box27686_30_gram1740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1738_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1740_run (by decide +kernel)

def box27686_30_gram1738 : Tree 12 := .split 20 0x87a3a3213210a2712130321021303210213032102130a051a941a273504354a1a471a37143713271 3 7 (80466550703160) box27686_30_gram1739 box27686_30_gram1740
private theorem box27686_30_gram1738_checked : box27686_30_gram1738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1737_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1738_run box27686_30_gram1738_left_eq box27686_30_gram1738_right_eq box27686_30_gram1739_checked box27686_30_gram1740_checked

private def box27686_30_gram1741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1737_right.bind (run row27686Orientation.signs 3 0x4351547175a1))).map Grid.toRows)
private def box27686_30_gram1741_run0 : Option (Grid 12) := box27686_30_gram1741_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1741_run0_eq : (box27686_30_gram1737_right.bind (run row27686Orientation.signs 3 0x4351547175a1)) = box27686_30_gram1741_run0 := by decide +kernel

private theorem box27686_30_gram1741_run : box27686_30_gram1737_right.bind (run row27686Orientation.signs 3 0x4351547175a1) = box27686_30_gram1741_run0 :=
  box27686_30_gram1741_run0_eq

private def box27686_30_gram1741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1741_run0 0 0 3 7 (80466550703160) false).map Grid.toRows)
private def box27686_30_gram1741_left : Option (Grid 12) := box27686_30_gram1741_leftRows.map Grid.ofRows
private theorem box27686_30_gram1741_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1741_run0 0 0 3 7 (80466550703160) false = box27686_30_gram1741_left := by decide +kernel

private def box27686_30_gram1741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1741_run0 0 0 3 7 (80466550703160) true).map Grid.toRows)
private def box27686_30_gram1741_right : Option (Grid 12) := box27686_30_gram1741_rightRows.map Grid.ofRows
private theorem box27686_30_gram1741_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1741_run0 0 0 3 7 (80466550703160) true = box27686_30_gram1741_right := by decide +kernel

private def box27686_30_gram1742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1741_left.bind (run row27686Orientation.signs 4 0x4031849343717031))).map Grid.toRows)
private def box27686_30_gram1742_run0 : Option (Grid 12) := box27686_30_gram1742_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1742_run0_eq : (box27686_30_gram1741_left.bind (run row27686Orientation.signs 4 0x4031849343717031)) = box27686_30_gram1742_run0 := by decide +kernel

private theorem box27686_30_gram1742_run : box27686_30_gram1741_left.bind (run row27686Orientation.signs 4 0x4031849343717031) = box27686_30_gram1742_run0 :=
  box27686_30_gram1742_run0_eq

private def box27686_30_gram1742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1742_run0 0 0 1 10 (86013174373092) false).map Grid.toRows)
private def box27686_30_gram1742_left : Option (Grid 12) := box27686_30_gram1742_leftRows.map Grid.ofRows
private theorem box27686_30_gram1742_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1742_run0 0 0 1 10 (86013174373092) false = box27686_30_gram1742_left := by decide +kernel

private def box27686_30_gram1742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1742_run0 0 0 1 10 (86013174373092) true).map Grid.toRows)
private def box27686_30_gram1742_right : Option (Grid 12) := box27686_30_gram1742_rightRows.map Grid.ofRows
private theorem box27686_30_gram1742_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1742_run0 0 0 1 10 (86013174373092) true = box27686_30_gram1742_right := by decide +kernel

private def box27686_30_gram1743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1742_left.bind (run row27686Orientation.signs 11 0x8174847187418490983084738173807387a187a3a371))).map Grid.toRows)
private def box27686_30_gram1743_run0 : Option (Grid 12) := box27686_30_gram1743_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1743_run0_eq : (box27686_30_gram1742_left.bind (run row27686Orientation.signs 11 0x8174847187418490983084738173807387a187a3a371)) = box27686_30_gram1743_run0 := by decide +kernel

private theorem box27686_30_gram1743_run : box27686_30_gram1742_left.bind (run row27686Orientation.signs 11 0x8174847187418490983084738173807387a187a3a371) = box27686_30_gram1743_run0 :=
  box27686_30_gram1743_run0_eq

def box27686_30_gram1743 : Tree 12 := .close 11 0x8174847187418490983084738173807387a187a3a371
private theorem box27686_30_gram1743_checked : box27686_30_gram1743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1742_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1743_run (by decide +kernel)

private def box27686_30_gram1744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1742_right.bind (run row27686Orientation.signs 14 0xa981a9719871a941973181909174978391809830807387a187a3a371))).map Grid.toRows)
private def box27686_30_gram1744_run0 : Option (Grid 12) := box27686_30_gram1744_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1744_run0_eq : (box27686_30_gram1742_right.bind (run row27686Orientation.signs 14 0xa981a9719871a941973181909174978391809830807387a187a3a371)) = box27686_30_gram1744_run0 := by decide +kernel

private theorem box27686_30_gram1744_run : box27686_30_gram1742_right.bind (run row27686Orientation.signs 14 0xa981a9719871a941973181909174978391809830807387a187a3a371) = box27686_30_gram1744_run0 :=
  box27686_30_gram1744_run0_eq

def box27686_30_gram1744 : Tree 12 := .close 14 0xa981a9719871a941973181909174978391809830807387a187a3a371
private theorem box27686_30_gram1744_checked : box27686_30_gram1744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1742_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1744_run (by decide +kernel)

def box27686_30_gram1742 : Tree 12 := .split 4 0x4031849343717031 1 10 (86013174373092) box27686_30_gram1743 box27686_30_gram1744
private theorem box27686_30_gram1742_checked : box27686_30_gram1742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1741_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1742_run box27686_30_gram1742_left_eq box27686_30_gram1742_right_eq box27686_30_gram1743_checked box27686_30_gram1744_checked

private def box27686_30_gram1745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1741_right.bind (run row27686Orientation.signs 12 0x213032105073403182302130a27391734371327187317031))).map Grid.toRows)
private def box27686_30_gram1745_run0 : Option (Grid 12) := box27686_30_gram1745_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1745_run0_eq : (box27686_30_gram1741_right.bind (run row27686Orientation.signs 12 0x213032105073403182302130a27391734371327187317031)) = box27686_30_gram1745_run0 := by decide +kernel

private theorem box27686_30_gram1745_run : box27686_30_gram1741_right.bind (run row27686Orientation.signs 12 0x213032105073403182302130a27391734371327187317031) = box27686_30_gram1745_run0 :=
  box27686_30_gram1745_run0_eq

private def box27686_30_gram1745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1745_run0 0 0 1 10 (86013174373092) false).map Grid.toRows)
private def box27686_30_gram1745_left : Option (Grid 12) := box27686_30_gram1745_leftRows.map Grid.ofRows
private theorem box27686_30_gram1745_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1745_run0 0 0 1 10 (86013174373092) false = box27686_30_gram1745_left := by decide +kernel

private def box27686_30_gram1745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1745_run0 0 0 1 10 (86013174373092) true).map Grid.toRows)
private def box27686_30_gram1745_right : Option (Grid 12) := box27686_30_gram1745_rightRows.map Grid.ofRows
private theorem box27686_30_gram1745_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1745_run0 0 0 1 10 (86013174373092) true = box27686_30_gram1745_right := by decide +kernel

private def box27686_30_gram1746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1745_left.bind (run row27686Orientation.signs 26 0x874184a0849098109174978390838173807387a1984184a084a78493807387a282a198308273807387a3a073a471a371a271a051))).map Grid.toRows)
private def box27686_30_gram1746_run0 : Option (Grid 12) := box27686_30_gram1746_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1746_run0_eq : (box27686_30_gram1745_left.bind (run row27686Orientation.signs 26 0x874184a0849098109174978390838173807387a1984184a084a78493807387a282a198308273807387a3a073a471a371a271a051)) = box27686_30_gram1746_run0 := by decide +kernel

private theorem box27686_30_gram1746_run : box27686_30_gram1745_left.bind (run row27686Orientation.signs 26 0x874184a0849098109174978390838173807387a1984184a084a78493807387a282a198308273807387a3a073a471a371a271a051) = box27686_30_gram1746_run0 :=
  box27686_30_gram1746_run0_eq

def box27686_30_gram1746 : Tree 12 := .close 26 0x874184a0849098109174978390838173807387a1984184a084a78493807387a282a198308273807387a3a073a471a371a271a051
private theorem box27686_30_gram1746_checked : box27686_30_gram1746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1745_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1746_run (by decide +kernel)

private def box27686_30_gram1747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1745_right.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_30_gram1747_run0 : Option (Grid 12) := box27686_30_gram1747_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1747_run0_eq : (box27686_30_gram1745_right.bind (run row27686Orientation.signs 1 0xa051)) = box27686_30_gram1747_run0 := by decide +kernel

private theorem box27686_30_gram1747_run : box27686_30_gram1745_right.bind (run row27686Orientation.signs 1 0xa051) = box27686_30_gram1747_run0 :=
  box27686_30_gram1747_run0_eq

private def box27686_30_gram1747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1747_run0 0 0 1 7 (-84639442869885) false).map Grid.toRows)
private def box27686_30_gram1747_left : Option (Grid 12) := box27686_30_gram1747_leftRows.map Grid.ofRows
private theorem box27686_30_gram1747_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1747_run0 0 0 1 7 (-84639442869885) false = box27686_30_gram1747_left := by decide +kernel

private def box27686_30_gram1747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1747_run0 0 0 1 7 (-84639442869885) true).map Grid.toRows)
private def box27686_30_gram1747_right : Option (Grid 12) := box27686_30_gram1747_rightRows.map Grid.ofRows
private theorem box27686_30_gram1747_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1747_run0 0 0 1 7 (-84639442869885) true = box27686_30_gram1747_right := by decide +kernel

private def box27686_30_gram1748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1747_left.bind (run row27686Orientation.signs 13 0x81748493817387a1984084a787a384938073a471a37143718731))).map Grid.toRows)
private def box27686_30_gram1748_run0 : Option (Grid 12) := box27686_30_gram1748_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1748_run0_eq : (box27686_30_gram1747_left.bind (run row27686Orientation.signs 13 0x81748493817387a1984084a787a384938073a471a37143718731)) = box27686_30_gram1748_run0 := by decide +kernel

private theorem box27686_30_gram1748_run : box27686_30_gram1747_left.bind (run row27686Orientation.signs 13 0x81748493817387a1984084a787a384938073a471a37143718731) = box27686_30_gram1748_run0 :=
  box27686_30_gram1748_run0_eq

def box27686_30_gram1748 : Tree 12 := .close 13 0x81748493817387a1984084a787a384938073a471a37143718731
private theorem box27686_30_gram1748_checked : box27686_30_gram1748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1747_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1748_run (by decide +kernel)

private def box27686_30_gram1749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1747_right.bind (run row27686Orientation.signs 21 0x10a880a4a084817484938173807387a184a18471984084a787a380a38493a073a471a371437187317031))).map Grid.toRows)
private def box27686_30_gram1749_run0 : Option (Grid 12) := box27686_30_gram1749_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1749_run0_eq : (box27686_30_gram1747_right.bind (run row27686Orientation.signs 21 0x10a880a4a084817484938173807387a184a18471984084a787a380a38493a073a471a371437187317031)) = box27686_30_gram1749_run0 := by decide +kernel

private theorem box27686_30_gram1749_run : box27686_30_gram1747_right.bind (run row27686Orientation.signs 21 0x10a880a4a084817484938173807387a184a18471984084a787a380a38493a073a471a371437187317031) = box27686_30_gram1749_run0 :=
  box27686_30_gram1749_run0_eq

def box27686_30_gram1749 : Tree 12 := .close 21 0x10a880a4a084817484938173807387a184a18471984084a787a380a38493a073a471a371437187317031
private theorem box27686_30_gram1749_checked : box27686_30_gram1749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1747_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1749_run (by decide +kernel)

def box27686_30_gram1747 : Tree 12 := .split 1 0xa051 1 7 (-84639442869885) box27686_30_gram1748 box27686_30_gram1749
private theorem box27686_30_gram1747_checked : box27686_30_gram1747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1745_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1747_run box27686_30_gram1747_left_eq box27686_30_gram1747_right_eq box27686_30_gram1748_checked box27686_30_gram1749_checked

def box27686_30_gram1745 : Tree 12 := .split 12 0x213032105073403182302130a27391734371327187317031 1 10 (86013174373092) box27686_30_gram1746 box27686_30_gram1747
private theorem box27686_30_gram1745_checked : box27686_30_gram1745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1741_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1745_run box27686_30_gram1745_left_eq box27686_30_gram1745_right_eq box27686_30_gram1746_checked box27686_30_gram1747_checked

def box27686_30_gram1741 : Tree 12 := .split 3 0x4351547175a1 3 7 (80466550703160) box27686_30_gram1742 box27686_30_gram1745
private theorem box27686_30_gram1741_checked : box27686_30_gram1741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1737_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1741_run box27686_30_gram1741_left_eq box27686_30_gram1741_right_eq box27686_30_gram1742_checked box27686_30_gram1745_checked

def box27686_30_gram1737 : Tree 12 := .split 0 0x0 1 7 (-95592057053141) box27686_30_gram1738 box27686_30_gram1741
private theorem box27686_30_gram1737_checked : box27686_30_gram1737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1736_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1737_run box27686_30_gram1737_left_eq box27686_30_gram1737_right_eq box27686_30_gram1738_checked box27686_30_gram1741_checked

private theorem box27686_30_gram1750_run : box27686_30_gram1736_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1736_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1736_right

private def box27686_30_gram1750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1736_right 0 0 1 7 (-95592057053141) false).map Grid.toRows)
private def box27686_30_gram1750_left : Option (Grid 12) := box27686_30_gram1750_leftRows.map Grid.ofRows
private theorem box27686_30_gram1750_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1736_right 0 0 1 7 (-95592057053141) false = box27686_30_gram1750_left := by decide +kernel

private def box27686_30_gram1750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1736_right 0 0 1 7 (-95592057053141) true).map Grid.toRows)
private def box27686_30_gram1750_right : Option (Grid 12) := box27686_30_gram1750_rightRows.map Grid.ofRows
private theorem box27686_30_gram1750_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1736_right 0 0 1 7 (-95592057053141) true = box27686_30_gram1750_right := by decide +kernel

private def box27686_30_gram1751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1750_left.bind (run row27686Orientation.signs 14 0x3210a341403121304351a051507375a154a1a4714371327187317031))).map Grid.toRows)
private def box27686_30_gram1751_run0 : Option (Grid 12) := box27686_30_gram1751_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1751_run0_eq : (box27686_30_gram1750_left.bind (run row27686Orientation.signs 14 0x3210a341403121304351a051507375a154a1a4714371327187317031)) = box27686_30_gram1751_run0 := by decide +kernel

private theorem box27686_30_gram1751_run : box27686_30_gram1750_left.bind (run row27686Orientation.signs 14 0x3210a341403121304351a051507375a154a1a4714371327187317031) = box27686_30_gram1751_run0 :=
  box27686_30_gram1751_run0_eq

private def box27686_30_gram1751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1751_run0 0 0 3 7 (80466550703160) false).map Grid.toRows)
private def box27686_30_gram1751_left : Option (Grid 12) := box27686_30_gram1751_leftRows.map Grid.ofRows
private theorem box27686_30_gram1751_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1751_run0 0 0 3 7 (80466550703160) false = box27686_30_gram1751_left := by decide +kernel

private def box27686_30_gram1751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1751_run0 0 0 3 7 (80466550703160) true).map Grid.toRows)
private def box27686_30_gram1751_right : Option (Grid 12) := box27686_30_gram1751_rightRows.map Grid.ofRows
private theorem box27686_30_gram1751_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1751_run0 0 0 3 7 (80466550703160) true = box27686_30_gram1751_right := by decide +kernel

private def box27686_30_gram1752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1751_left.bind (run row27686Orientation.signs 32 0xa741a490a980984071a890a881948094a084a17491748793819397839173807340819741903187a084a0a4908490a980a9409840a08491749783807387a084a08490a9809840807387a0807387a084a084a78493807387a098309173a07380737031))).map Grid.toRows)
private def box27686_30_gram1752_run0 : Option (Grid 12) := box27686_30_gram1752_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1752_run0_eq : (box27686_30_gram1751_left.bind (run row27686Orientation.signs 32 0xa741a490a980984071a890a881948094a084a17491748793819397839173807340819741903187a084a0a4908490a980a9409840a08491749783807387a084a08490a9809840807387a0807387a084a084a78493807387a098309173a07380737031)) = box27686_30_gram1752_run0 := by decide +kernel

private def box27686_30_gram1752_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1752_run0.bind (run row27686Orientation.signs 17 0xa741a490a980984071a890a881948094a084a1749174879381939783917380734081))).map Grid.toRows)
private def box27686_30_gram1752_run32 : Option (Grid 12) := box27686_30_gram1752_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1752_run32_eq : (box27686_30_gram1752_run0.bind (run row27686Orientation.signs 17 0xa741a490a980984071a890a881948094a084a1749174879381939783917380734081)) = box27686_30_gram1752_run32 := by decide +kernel

private theorem box27686_30_gram1752_run : box27686_30_gram1751_left.bind (run row27686Orientation.signs 49 0xa741a490a980984071a890a881948094a084a17491748793819397839173807340819741903187a084a0a4908490a980a9409840a08491749783807387a084a08490a9809840807387a0807387a084a084a78493807387a098309173a07380737031) = box27686_30_gram1752_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xa741a490a980984071a890a881948094a084a17491748793819397839173807340819741903187a084a0a4908490a980a9409840a08491749783807387a084a08490a9809840807387a0807387a084a084a78493807387a098309173a07380737031 box27686_30_gram1752_run0_eq (box27686_30_gram1752_run32_eq)

def box27686_30_gram1752 : Tree 12 := .close 49 0xa741a490a980984071a890a881948094a084a17491748793819397839173807340819741903187a084a0a4908490a980a9409840a08491749783807387a084a08490a9809840807387a0807387a084a084a78493807387a098309173a07380737031
private theorem box27686_30_gram1752_checked : box27686_30_gram1752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1751_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1752_run (by decide +kernel)

private def box27686_30_gram1753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1751_right.bind (run row27686Orientation.signs 7 0x73212130321071a5217332717531))).map Grid.toRows)
private def box27686_30_gram1753_run0 : Option (Grid 12) := box27686_30_gram1753_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1753_run0_eq : (box27686_30_gram1751_right.bind (run row27686Orientation.signs 7 0x73212130321071a5217332717531)) = box27686_30_gram1753_run0 := by decide +kernel

private theorem box27686_30_gram1753_run : box27686_30_gram1751_right.bind (run row27686Orientation.signs 7 0x73212130321071a5217332717531) = box27686_30_gram1753_run0 :=
  box27686_30_gram1753_run0_eq

def box27686_30_gram1753 : Tree 12 := .close 7 0x73212130321071a5217332717531
private theorem box27686_30_gram1753_checked : box27686_30_gram1753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1751_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1753_run (by decide +kernel)

def box27686_30_gram1751 : Tree 12 := .split 14 0x3210a341403121304351a051507375a154a1a4714371327187317031 3 7 (80466550703160) box27686_30_gram1752 box27686_30_gram1753
private theorem box27686_30_gram1751_checked : box27686_30_gram1751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1750_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1751_run box27686_30_gram1751_left_eq box27686_30_gram1751_right_eq box27686_30_gram1752_checked box27686_30_gram1753_checked

private def box27686_30_gram1754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1750_right.bind (run row27686Orientation.signs 6 0x5073435175a154a1a4717031))).map Grid.toRows)
private def box27686_30_gram1754_run0 : Option (Grid 12) := box27686_30_gram1754_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1754_run0_eq : (box27686_30_gram1750_right.bind (run row27686Orientation.signs 6 0x5073435175a154a1a4717031)) = box27686_30_gram1754_run0 := by decide +kernel

private theorem box27686_30_gram1754_run : box27686_30_gram1750_right.bind (run row27686Orientation.signs 6 0x5073435175a154a1a4717031) = box27686_30_gram1754_run0 :=
  box27686_30_gram1754_run0_eq

private def box27686_30_gram1754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1754_run0 0 0 3 7 (80466550703160) false).map Grid.toRows)
private def box27686_30_gram1754_left : Option (Grid 12) := box27686_30_gram1754_leftRows.map Grid.ofRows
private theorem box27686_30_gram1754_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1754_run0 0 0 3 7 (80466550703160) false = box27686_30_gram1754_left := by decide +kernel

private def box27686_30_gram1754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1754_run0 0 0 3 7 (80466550703160) true).map Grid.toRows)
private def box27686_30_gram1754_right : Option (Grid 12) := box27686_30_gram1754_rightRows.map Grid.ofRows
private theorem box27686_30_gram1754_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1754_run0 0 0 3 7 (80466550703160) true = box27686_30_gram1754_right := by decide +kernel

private def box27686_30_gram1755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1754_left.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_30_gram1755_run0 : Option (Grid 12) := box27686_30_gram1755_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1755_run0_eq : (box27686_30_gram1754_left.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_30_gram1755_run0 := by decide +kernel

private theorem box27686_30_gram1755_run : box27686_30_gram1754_left.bind (run row27686Orientation.signs 2 0x40314371) = box27686_30_gram1755_run0 :=
  box27686_30_gram1755_run0_eq

private def box27686_30_gram1755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1755_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
private def box27686_30_gram1755_left : Option (Grid 12) := box27686_30_gram1755_leftRows.map Grid.ofRows
private theorem box27686_30_gram1755_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1755_run0 0 0 1 10 (108467895340888) false = box27686_30_gram1755_left := by decide +kernel

private def box27686_30_gram1755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1755_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
private def box27686_30_gram1755_right : Option (Grid 12) := box27686_30_gram1755_rightRows.map Grid.ofRows
private theorem box27686_30_gram1755_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1755_run0 0 0 1 10 (108467895340888) true = box27686_30_gram1755_right := by decide +kernel

private def box27686_30_gram1756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1755_left.bind (run row27686Orientation.signs 2 0xa051a941))).map Grid.toRows)
private def box27686_30_gram1756_run0 : Option (Grid 12) := box27686_30_gram1756_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1756_run0_eq : (box27686_30_gram1755_left.bind (run row27686Orientation.signs 2 0xa051a941)) = box27686_30_gram1756_run0 := by decide +kernel

private theorem box27686_30_gram1756_run : box27686_30_gram1755_left.bind (run row27686Orientation.signs 2 0xa051a941) = box27686_30_gram1756_run0 :=
  box27686_30_gram1756_run0_eq

private def box27686_30_gram1756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1756_run0 0 0 1 7 (-84639442869885) false).map Grid.toRows)
private def box27686_30_gram1756_left : Option (Grid 12) := box27686_30_gram1756_leftRows.map Grid.ofRows
private theorem box27686_30_gram1756_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1756_run0 0 0 1 7 (-84639442869885) false = box27686_30_gram1756_left := by decide +kernel

private def box27686_30_gram1756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1756_run0 0 0 1 7 (-84639442869885) true).map Grid.toRows)
private def box27686_30_gram1756_right : Option (Grid 12) := box27686_30_gram1756_rightRows.map Grid.ofRows
private theorem box27686_30_gram1756_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1756_run0 0 0 1 7 (-84639442869885) true = box27686_30_gram1756_right := by decide +kernel

private def box27686_30_gram1757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1756_left.bind (run row27686Orientation.signs 20 0xa1949174a983978387a1a34198a0a940984084a787a380a384939173a073a471a371437187317031))).map Grid.toRows)
private def box27686_30_gram1757_run0 : Option (Grid 12) := box27686_30_gram1757_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1757_run0_eq : (box27686_30_gram1756_left.bind (run row27686Orientation.signs 20 0xa1949174a983978387a1a34198a0a940984084a787a380a384939173a073a471a371437187317031)) = box27686_30_gram1757_run0 := by decide +kernel

private theorem box27686_30_gram1757_run : box27686_30_gram1756_left.bind (run row27686Orientation.signs 20 0xa1949174a983978387a1a34198a0a940984084a787a380a384939173a073a471a371437187317031) = box27686_30_gram1757_run0 :=
  box27686_30_gram1757_run0_eq

def box27686_30_gram1757 : Tree 12 := .close 20 0xa1949174a983978387a1a34198a0a940984084a787a380a384939173a073a471a371437187317031
private theorem box27686_30_gram1757_checked : box27686_30_gram1757.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1756_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1757_run (by decide +kernel)

private def box27686_30_gram1758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1756_right.bind (run row27686Orientation.signs 31 0x10939083987387a180a19841974180a4a0849174849381939783917384a0983091749783807387a198719741403187a3a073914384a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram1758_run0 : Option (Grid 12) := box27686_30_gram1758_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1758_run0_eq : (box27686_30_gram1756_right.bind (run row27686Orientation.signs 31 0x10939083987387a180a19841974180a4a0849174849381939783917384a0983091749783807387a198719741403187a3a073914384a1a471a37143717031)) = box27686_30_gram1758_run0 := by decide +kernel

private theorem box27686_30_gram1758_run : box27686_30_gram1756_right.bind (run row27686Orientation.signs 31 0x10939083987387a180a19841974180a4a0849174849381939783917384a0983091749783807387a198719741403187a3a073914384a1a471a37143717031) = box27686_30_gram1758_run0 :=
  box27686_30_gram1758_run0_eq

def box27686_30_gram1758 : Tree 12 := .close 31 0x10939083987387a180a19841974180a4a0849174849381939783917384a0983091749783807387a198719741403187a3a073914384a1a471a37143717031
private theorem box27686_30_gram1758_checked : box27686_30_gram1758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1756_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1758_run (by decide +kernel)

def box27686_30_gram1756 : Tree 12 := .split 2 0xa051a941 1 7 (-84639442869885) box27686_30_gram1757 box27686_30_gram1758
private theorem box27686_30_gram1756_checked : box27686_30_gram1756.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1755_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1756_run box27686_30_gram1756_left_eq box27686_30_gram1756_right_eq box27686_30_gram1757_checked box27686_30_gram1758_checked

private def box27686_30_gram1759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1755_right.bind (run row27686Orientation.signs 2 0xa051a941))).map Grid.toRows)
private def box27686_30_gram1759_run0 : Option (Grid 12) := box27686_30_gram1759_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1759_run0_eq : (box27686_30_gram1755_right.bind (run row27686Orientation.signs 2 0xa051a941)) = box27686_30_gram1759_run0 := by decide +kernel

private theorem box27686_30_gram1759_run : box27686_30_gram1755_right.bind (run row27686Orientation.signs 2 0xa051a941) = box27686_30_gram1759_run0 :=
  box27686_30_gram1759_run0_eq

private def box27686_30_gram1759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1759_run0 0 0 1 7 (-84639442869885) false).map Grid.toRows)
private def box27686_30_gram1759_left : Option (Grid 12) := box27686_30_gram1759_leftRows.map Grid.ofRows
private theorem box27686_30_gram1759_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1759_run0 0 0 1 7 (-84639442869885) false = box27686_30_gram1759_left := by decide +kernel

private def box27686_30_gram1759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1759_run0 0 0 1 7 (-84639442869885) true).map Grid.toRows)
private def box27686_30_gram1759_right : Option (Grid 12) := box27686_30_gram1759_rightRows.map Grid.ofRows
private theorem box27686_30_gram1759_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1759_run0 0 0 1 7 (-84639442869885) true = box27686_30_gram1759_right := by decide +kernel

private def box27686_30_gram1760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1759_left.bind (run row27686Orientation.signs 27 0xa980a91090a8a084917497838073984387a1874184a084938193807398a0a940984084a787a380a38493a0739143a471a37143717031))).map Grid.toRows)
private def box27686_30_gram1760_run0 : Option (Grid 12) := box27686_30_gram1760_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1760_run0_eq : (box27686_30_gram1759_left.bind (run row27686Orientation.signs 27 0xa980a91090a8a084917497838073984387a1874184a084938193807398a0a940984084a787a380a38493a0739143a471a37143717031)) = box27686_30_gram1760_run0 := by decide +kernel

private theorem box27686_30_gram1760_run : box27686_30_gram1759_left.bind (run row27686Orientation.signs 27 0xa980a91090a8a084917497838073984387a1874184a084938193807398a0a940984084a787a380a38493a0739143a471a37143717031) = box27686_30_gram1760_run0 :=
  box27686_30_gram1760_run0_eq

def box27686_30_gram1760 : Tree 12 := .close 27 0xa980a91090a8a084917497838073984387a1874184a084938193807398a0a940984084a787a380a38493a0739143a471a37143717031
private theorem box27686_30_gram1760_checked : box27686_30_gram1760.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1759_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1760_run (by decide +kernel)

private def box27686_30_gram1761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1759_right.bind (run row27686Orientation.signs 32 0x9731719491749783917387a181939783917387a18741917481939783984387a1874184a0849381938073403198a0a9409840983084a787a380a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_30_gram1761_run0 : Option (Grid 12) := box27686_30_gram1761_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1761_run0_eq : (box27686_30_gram1759_right.bind (run row27686Orientation.signs 32 0x9731719491749783917387a181939783917387a18741917481939783984387a1874184a0849381938073403198a0a9409840983084a787a380a3a0739143a471a37143717031)) = box27686_30_gram1761_run0 := by decide +kernel

private def box27686_30_gram1761_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1761_run0.bind (run row27686Orientation.signs 3 0x973171949174))).map Grid.toRows)
private def box27686_30_gram1761_run32 : Option (Grid 12) := box27686_30_gram1761_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1761_run32_eq : (box27686_30_gram1761_run0.bind (run row27686Orientation.signs 3 0x973171949174)) = box27686_30_gram1761_run32 := by decide +kernel

private theorem box27686_30_gram1761_run : box27686_30_gram1759_right.bind (run row27686Orientation.signs 35 0x9731719491749783917387a181939783917387a18741917481939783984387a1874184a0849381938073403198a0a9409840983084a787a380a3a0739143a471a37143717031) = box27686_30_gram1761_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x9731719491749783917387a181939783917387a18741917481939783984387a1874184a0849381938073403198a0a9409840983084a787a380a3a0739143a471a37143717031 box27686_30_gram1761_run0_eq (box27686_30_gram1761_run32_eq)

def box27686_30_gram1761 : Tree 12 := .close 35 0x9731719491749783917387a181939783917387a18741917481939783984387a1874184a0849381938073403198a0a9409840983084a787a380a3a0739143a471a37143717031
private theorem box27686_30_gram1761_checked : box27686_30_gram1761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1759_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1761_run (by decide +kernel)

def box27686_30_gram1759 : Tree 12 := .split 2 0xa051a941 1 7 (-84639442869885) box27686_30_gram1760 box27686_30_gram1761
private theorem box27686_30_gram1759_checked : box27686_30_gram1759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1755_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1759_run box27686_30_gram1759_left_eq box27686_30_gram1759_right_eq box27686_30_gram1760_checked box27686_30_gram1761_checked

def box27686_30_gram1755 : Tree 12 := .split 2 0x40314371 1 10 (108467895340888) box27686_30_gram1756 box27686_30_gram1759
private theorem box27686_30_gram1755_checked : box27686_30_gram1755.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1754_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1755_run box27686_30_gram1755_left_eq box27686_30_gram1755_right_eq box27686_30_gram1756_checked box27686_30_gram1759_checked

private def box27686_30_gram1762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1754_right.bind (run row27686Orientation.signs 2 0x43718731))).map Grid.toRows)
private def box27686_30_gram1762_run0 : Option (Grid 12) := box27686_30_gram1762_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1762_run0_eq : (box27686_30_gram1754_right.bind (run row27686Orientation.signs 2 0x43718731)) = box27686_30_gram1762_run0 := by decide +kernel

private theorem box27686_30_gram1762_run : box27686_30_gram1754_right.bind (run row27686Orientation.signs 2 0x43718731) = box27686_30_gram1762_run0 :=
  box27686_30_gram1762_run0_eq

private def box27686_30_gram1762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1762_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
private def box27686_30_gram1762_left : Option (Grid 12) := box27686_30_gram1762_leftRows.map Grid.ofRows
private theorem box27686_30_gram1762_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1762_run0 0 0 1 10 (108467895340888) false = box27686_30_gram1762_left := by decide +kernel

private def box27686_30_gram1762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1762_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
private def box27686_30_gram1762_right : Option (Grid 12) := box27686_30_gram1762_rightRows.map Grid.ofRows
private theorem box27686_30_gram1762_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1762_run0 0 0 1 10 (108467895340888) true = box27686_30_gram1762_right := by decide +kernel

private def box27686_30_gram1763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1762_left.bind (run row27686Orientation.signs 3 0x4031a051a941))).map Grid.toRows)
private def box27686_30_gram1763_run0 : Option (Grid 12) := box27686_30_gram1763_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1763_run0_eq : (box27686_30_gram1762_left.bind (run row27686Orientation.signs 3 0x4031a051a941)) = box27686_30_gram1763_run0 := by decide +kernel

private theorem box27686_30_gram1763_run : box27686_30_gram1762_left.bind (run row27686Orientation.signs 3 0x4031a051a941) = box27686_30_gram1763_run0 :=
  box27686_30_gram1763_run0_eq

private def box27686_30_gram1763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1763_run0 0 0 1 7 (-84639442869885) false).map Grid.toRows)
private def box27686_30_gram1763_left : Option (Grid 12) := box27686_30_gram1763_leftRows.map Grid.ofRows
private theorem box27686_30_gram1763_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1763_run0 0 0 1 7 (-84639442869885) false = box27686_30_gram1763_left := by decide +kernel

private def box27686_30_gram1763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1763_run0 0 0 1 7 (-84639442869885) true).map Grid.toRows)
private def box27686_30_gram1763_right : Option (Grid 12) := box27686_30_gram1763_rightRows.map Grid.ofRows
private theorem box27686_30_gram1763_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1763_run0 0 0 1 7 (-84639442869885) true = box27686_30_gram1763_right := by decide +kernel

private def box27686_30_gram1764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1763_left.bind (run row27686Orientation.signs 17 0x917497839183817387a198a0a940984084a787a384939173a0738073a471a3717031))).map Grid.toRows)
private def box27686_30_gram1764_run0 : Option (Grid 12) := box27686_30_gram1764_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1764_run0_eq : (box27686_30_gram1763_left.bind (run row27686Orientation.signs 17 0x917497839183817387a198a0a940984084a787a384939173a0738073a471a3717031)) = box27686_30_gram1764_run0 := by decide +kernel

private theorem box27686_30_gram1764_run : box27686_30_gram1763_left.bind (run row27686Orientation.signs 17 0x917497839183817387a198a0a940984084a787a384939173a0738073a471a3717031) = box27686_30_gram1764_run0 :=
  box27686_30_gram1764_run0_eq

def box27686_30_gram1764 : Tree 12 := .close 17 0x917497839183817387a198a0a940984084a787a384939173a0738073a471a3717031
private theorem box27686_30_gram1764_checked : box27686_30_gram1764.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1763_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1764_run (by decide +kernel)

private def box27686_30_gram1765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1763_right.bind (run row27686Orientation.signs 30 0x9084807387a1408198a084a081a084909840a08484938193a983807387a1403198a084a0a9409840983084a787a380a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_30_gram1765_run0 : Option (Grid 12) := box27686_30_gram1765_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1765_run0_eq : (box27686_30_gram1763_right.bind (run row27686Orientation.signs 30 0x9084807387a1408198a084a081a084909840a08484938193a983807387a1403198a084a0a9409840983084a787a380a3a0739143a471a37143717031)) = box27686_30_gram1765_run0 := by decide +kernel

private theorem box27686_30_gram1765_run : box27686_30_gram1763_right.bind (run row27686Orientation.signs 30 0x9084807387a1408198a084a081a084909840a08484938193a983807387a1403198a084a0a9409840983084a787a380a3a0739143a471a37143717031) = box27686_30_gram1765_run0 :=
  box27686_30_gram1765_run0_eq

def box27686_30_gram1765 : Tree 12 := .close 30 0x9084807387a1408198a084a081a084909840a08484938193a983807387a1403198a084a0a9409840983084a787a380a3a0739143a471a37143717031
private theorem box27686_30_gram1765_checked : box27686_30_gram1765.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1763_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1765_run (by decide +kernel)

def box27686_30_gram1763 : Tree 12 := .split 3 0x4031a051a941 1 7 (-84639442869885) box27686_30_gram1764 box27686_30_gram1765
private theorem box27686_30_gram1763_checked : box27686_30_gram1763.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1762_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1763_run box27686_30_gram1763_left_eq box27686_30_gram1763_right_eq box27686_30_gram1764_checked box27686_30_gram1765_checked

private def box27686_30_gram1766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1762_right.bind (run row27686Orientation.signs 7 0x4031435184a775a154a1a471a051))).map Grid.toRows)
private def box27686_30_gram1766_run0 : Option (Grid 12) := box27686_30_gram1766_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1766_run0_eq : (box27686_30_gram1762_right.bind (run row27686Orientation.signs 7 0x4031435184a775a154a1a471a051)) = box27686_30_gram1766_run0 := by decide +kernel

private theorem box27686_30_gram1766_run : box27686_30_gram1762_right.bind (run row27686Orientation.signs 7 0x4031435184a775a154a1a471a051) = box27686_30_gram1766_run0 :=
  box27686_30_gram1766_run0_eq

private def box27686_30_gram1766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1766_run0 0 0 1 7 (-84639442869885) false).map Grid.toRows)
private def box27686_30_gram1766_left : Option (Grid 12) := box27686_30_gram1766_leftRows.map Grid.ofRows
private theorem box27686_30_gram1766_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1766_run0 0 0 1 7 (-84639442869885) false = box27686_30_gram1766_left := by decide +kernel

private def box27686_30_gram1766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1766_run0 0 0 1 7 (-84639442869885) true).map Grid.toRows)
private def box27686_30_gram1766_right : Option (Grid 12) := box27686_30_gram1766_rightRows.map Grid.ofRows
private theorem box27686_30_gram1766_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1766_run0 0 0 1 7 (-84639442869885) true = box27686_30_gram1766_right := by decide +kernel

private def box27686_30_gram1767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1766_left.bind (run row27686Orientation.signs 18 0x93a8a39898a3a98398a0a9409840a3758493a073807375a1a471a3715371437175317031))).map Grid.toRows)
private def box27686_30_gram1767_run0 : Option (Grid 12) := box27686_30_gram1767_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1767_run0_eq : (box27686_30_gram1766_left.bind (run row27686Orientation.signs 18 0x93a8a39898a3a98398a0a9409840a3758493a073807375a1a471a3715371437175317031)) = box27686_30_gram1767_run0 := by decide +kernel

private theorem box27686_30_gram1767_run : box27686_30_gram1766_left.bind (run row27686Orientation.signs 18 0x93a8a39898a3a98398a0a9409840a3758493a073807375a1a471a3715371437175317031) = box27686_30_gram1767_run0 :=
  box27686_30_gram1767_run0_eq

def box27686_30_gram1767 : Tree 12 := .close 18 0x93a8a39898a3a98398a0a9409840a3758493a073807375a1a471a3715371437175317031
private theorem box27686_30_gram1767_checked : box27686_30_gram1767.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1766_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1767_run (by decide +kernel)

private def box27686_30_gram1768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1766_right.bind (run row27686Orientation.signs 7 0x984084a0807387a3a471a3717031))).map Grid.toRows)
private def box27686_30_gram1768_run0 : Option (Grid 12) := box27686_30_gram1768_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1768_run0_eq : (box27686_30_gram1766_right.bind (run row27686Orientation.signs 7 0x984084a0807387a3a471a3717031)) = box27686_30_gram1768_run0 := by decide +kernel

private theorem box27686_30_gram1768_run : box27686_30_gram1766_right.bind (run row27686Orientation.signs 7 0x984084a0807387a3a471a3717031) = box27686_30_gram1768_run0 :=
  box27686_30_gram1768_run0_eq

private def box27686_30_gram1768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1768_run0 0 0 3 7 (86332350202833) false).map Grid.toRows)
private def box27686_30_gram1768_left : Option (Grid 12) := box27686_30_gram1768_leftRows.map Grid.ofRows
private theorem box27686_30_gram1768_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1768_run0 0 0 3 7 (86332350202833) false = box27686_30_gram1768_left := by decide +kernel

private def box27686_30_gram1768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1768_run0 0 0 3 7 (86332350202833) true).map Grid.toRows)
private def box27686_30_gram1768_right : Option (Grid 12) := box27686_30_gram1768_rightRows.map Grid.ofRows
private theorem box27686_30_gram1768_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1768_run0 0 0 3 7 (86332350202833) true = box27686_30_gram1768_right := by decide +kernel

private def box27686_30_gram1769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1768_left.bind (run row27686Orientation.signs 11 0x81a787938193917397319174978387a1819391434371))).map Grid.toRows)
private def box27686_30_gram1769_run0 : Option (Grid 12) := box27686_30_gram1769_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1769_run0_eq : (box27686_30_gram1768_left.bind (run row27686Orientation.signs 11 0x81a787938193917397319174978387a1819391434371)) = box27686_30_gram1769_run0 := by decide +kernel

private theorem box27686_30_gram1769_run : box27686_30_gram1768_left.bind (run row27686Orientation.signs 11 0x81a787938193917397319174978387a1819391434371) = box27686_30_gram1769_run0 :=
  box27686_30_gram1769_run0_eq

def box27686_30_gram1769 : Tree 12 := .close 11 0x81a787938193917397319174978387a1819391434371
private theorem box27686_30_gram1769_checked : box27686_30_gram1769.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1768_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1769_run (by decide +kernel)

private def box27686_30_gram1770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1768_right.bind (run row27686Orientation.signs 13 0x9174978391839173817387a181939174978387a1819391434371))).map Grid.toRows)
private def box27686_30_gram1770_run0 : Option (Grid 12) := box27686_30_gram1770_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1770_run0_eq : (box27686_30_gram1768_right.bind (run row27686Orientation.signs 13 0x9174978391839173817387a181939174978387a1819391434371)) = box27686_30_gram1770_run0 := by decide +kernel

private theorem box27686_30_gram1770_run : box27686_30_gram1768_right.bind (run row27686Orientation.signs 13 0x9174978391839173817387a181939174978387a1819391434371) = box27686_30_gram1770_run0 :=
  box27686_30_gram1770_run0_eq

def box27686_30_gram1770 : Tree 12 := .close 13 0x9174978391839173817387a181939174978387a1819391434371
private theorem box27686_30_gram1770_checked : box27686_30_gram1770.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1768_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1770_run (by decide +kernel)

def box27686_30_gram1768 : Tree 12 := .split 7 0x984084a0807387a3a471a3717031 3 7 (86332350202833) box27686_30_gram1769 box27686_30_gram1770
private theorem box27686_30_gram1768_checked : box27686_30_gram1768.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1766_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1768_run box27686_30_gram1768_left_eq box27686_30_gram1768_right_eq box27686_30_gram1769_checked box27686_30_gram1770_checked

def box27686_30_gram1766 : Tree 12 := .split 7 0x4031435184a775a154a1a471a051 1 7 (-84639442869885) box27686_30_gram1767 box27686_30_gram1768
private theorem box27686_30_gram1766_checked : box27686_30_gram1766.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1762_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1766_run box27686_30_gram1766_left_eq box27686_30_gram1766_right_eq box27686_30_gram1767_checked box27686_30_gram1768_checked

def box27686_30_gram1762 : Tree 12 := .split 2 0x43718731 1 10 (108467895340888) box27686_30_gram1763 box27686_30_gram1766
private theorem box27686_30_gram1762_checked : box27686_30_gram1762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1754_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1762_run box27686_30_gram1762_left_eq box27686_30_gram1762_right_eq box27686_30_gram1763_checked box27686_30_gram1766_checked

def box27686_30_gram1754 : Tree 12 := .split 6 0x5073435175a154a1a4717031 3 7 (80466550703160) box27686_30_gram1755 box27686_30_gram1762
private theorem box27686_30_gram1754_checked : box27686_30_gram1754.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1750_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1754_run box27686_30_gram1754_left_eq box27686_30_gram1754_right_eq box27686_30_gram1755_checked box27686_30_gram1762_checked

def box27686_30_gram1750 : Tree 12 := .split 0 0x0 1 7 (-95592057053141) box27686_30_gram1751 box27686_30_gram1754
private theorem box27686_30_gram1750_checked : box27686_30_gram1750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1736_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1750_run box27686_30_gram1750_left_eq box27686_30_gram1750_right_eq box27686_30_gram1751_checked box27686_30_gram1754_checked

def box27686_30_gram1736 : Tree 12 := .split 0 0x0 1 10 (97240534856990) box27686_30_gram1737 box27686_30_gram1750
private theorem box27686_30_gram1736_checked : box27686_30_gram1736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1735_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1736_run box27686_30_gram1736_left_eq box27686_30_gram1736_right_eq box27686_30_gram1737_checked box27686_30_gram1750_checked

private def box27686_30_gram1771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1735_right.bind (run row27686Orientation.signs 16 0x502121303210827371327032213032102130321082302130a273327176517531))).map Grid.toRows)
private def box27686_30_gram1771_run0 : Option (Grid 12) := box27686_30_gram1771_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1771_run0_eq : (box27686_30_gram1735_right.bind (run row27686Orientation.signs 16 0x502121303210827371327032213032102130321082302130a273327176517531)) = box27686_30_gram1771_run0 := by decide +kernel

private theorem box27686_30_gram1771_run : box27686_30_gram1735_right.bind (run row27686Orientation.signs 16 0x502121303210827371327032213032102130321082302130a273327176517531) = box27686_30_gram1771_run0 :=
  box27686_30_gram1771_run0_eq

private def box27686_30_gram1771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1771_run0 0 0 1 10 (97240534856990) false).map Grid.toRows)
private def box27686_30_gram1771_left : Option (Grid 12) := box27686_30_gram1771_leftRows.map Grid.ofRows
private theorem box27686_30_gram1771_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1771_run0 0 0 1 10 (97240534856990) false = box27686_30_gram1771_left := by decide +kernel

private def box27686_30_gram1771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1771_run0 0 0 1 10 (97240534856990) true).map Grid.toRows)
private def box27686_30_gram1771_right : Option (Grid 12) := box27686_30_gram1771_rightRows.map Grid.ofRows
private theorem box27686_30_gram1771_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1771_run0 0 0 1 10 (97240534856990) true = box27686_30_gram1771_right := by decide +kernel

private def box27686_30_gram1772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1771_left.bind (run row27686Orientation.signs 3 0xa321a271a051))).map Grid.toRows)
private def box27686_30_gram1772_run0 : Option (Grid 12) := box27686_30_gram1772_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1772_run0_eq : (box27686_30_gram1771_left.bind (run row27686Orientation.signs 3 0xa321a271a051)) = box27686_30_gram1772_run0 := by decide +kernel

private theorem box27686_30_gram1772_run : box27686_30_gram1771_left.bind (run row27686Orientation.signs 3 0xa321a271a051) = box27686_30_gram1772_run0 :=
  box27686_30_gram1772_run0_eq

private def box27686_30_gram1772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1772_run0 0 0 1 7 (-89832406992420) false).map Grid.toRows)
private def box27686_30_gram1772_left : Option (Grid 12) := box27686_30_gram1772_leftRows.map Grid.ofRows
private theorem box27686_30_gram1772_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1772_run0 0 0 1 7 (-89832406992420) false = box27686_30_gram1772_left := by decide +kernel

private def box27686_30_gram1772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1772_run0 0 0 1 7 (-89832406992420) true).map Grid.toRows)
private def box27686_30_gram1772_right : Option (Grid 12) := box27686_30_gram1772_rightRows.map Grid.ofRows
private theorem box27686_30_gram1772_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1772_run0 0 0 1 7 (-89832406992420) true = box27686_30_gram1772_right := by decide +kernel

private def box27686_30_gram1773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1772_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_30_gram1773_run0 : Option (Grid 12) := box27686_30_gram1773_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1773_run0_eq : (box27686_30_gram1772_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_30_gram1773_run0 := by decide +kernel

private theorem box27686_30_gram1773_run : box27686_30_gram1772_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_30_gram1773_run0 :=
  box27686_30_gram1773_run0_eq

def box27686_30_gram1773 : Tree 12 := .close 1 0x3271
private theorem box27686_30_gram1773_checked : box27686_30_gram1773.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1772_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1773_run (by decide +kernel)

private def box27686_30_gram1774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1772_right.bind (run row27686Orientation.signs 21 0x8174817387a184908173807387a1408184a0849098308493a073807387a282a1a4714371a27187317031))).map Grid.toRows)
private def box27686_30_gram1774_run0 : Option (Grid 12) := box27686_30_gram1774_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1774_run0_eq : (box27686_30_gram1772_right.bind (run row27686Orientation.signs 21 0x8174817387a184908173807387a1408184a0849098308493a073807387a282a1a4714371a27187317031)) = box27686_30_gram1774_run0 := by decide +kernel

private theorem box27686_30_gram1774_run : box27686_30_gram1772_right.bind (run row27686Orientation.signs 21 0x8174817387a184908173807387a1408184a0849098308493a073807387a282a1a4714371a27187317031) = box27686_30_gram1774_run0 :=
  box27686_30_gram1774_run0_eq

def box27686_30_gram1774 : Tree 12 := .close 21 0x8174817387a184908173807387a1408184a0849098308493a073807387a282a1a4714371a27187317031
private theorem box27686_30_gram1774_checked : box27686_30_gram1774.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1772_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1774_run (by decide +kernel)

def box27686_30_gram1772 : Tree 12 := .split 3 0xa321a271a051 1 7 (-89832406992420) box27686_30_gram1773 box27686_30_gram1774
private theorem box27686_30_gram1772_checked : box27686_30_gram1772.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1771_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1772_run box27686_30_gram1772_left_eq box27686_30_gram1772_right_eq box27686_30_gram1773_checked box27686_30_gram1774_checked

private def box27686_30_gram1775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1771_right.bind (run row27686Orientation.signs 4 0x61736320a0516021))).map Grid.toRows)
private def box27686_30_gram1775_run0 : Option (Grid 12) := box27686_30_gram1775_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1775_run0_eq : (box27686_30_gram1771_right.bind (run row27686Orientation.signs 4 0x61736320a0516021)) = box27686_30_gram1775_run0 := by decide +kernel

private theorem box27686_30_gram1775_run : box27686_30_gram1771_right.bind (run row27686Orientation.signs 4 0x61736320a0516021) = box27686_30_gram1775_run0 :=
  box27686_30_gram1775_run0_eq

private def box27686_30_gram1775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1775_run0 0 0 1 7 (-89832406992420) false).map Grid.toRows)
private def box27686_30_gram1775_left : Option (Grid 12) := box27686_30_gram1775_leftRows.map Grid.ofRows
private theorem box27686_30_gram1775_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1775_run0 0 0 1 7 (-89832406992420) false = box27686_30_gram1775_left := by decide +kernel

private def box27686_30_gram1775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1775_run0 0 0 1 7 (-89832406992420) true).map Grid.toRows)
private def box27686_30_gram1775_right : Option (Grid 12) := box27686_30_gram1775_rightRows.map Grid.ofRows
private theorem box27686_30_gram1775_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1775_run0 0 0 1 7 (-89832406992420) true = box27686_30_gram1775_right := by decide +kernel

private def box27686_30_gram1776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1775_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_30_gram1776_run0 : Option (Grid 12) := box27686_30_gram1776_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1776_run0_eq : (box27686_30_gram1775_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_30_gram1776_run0 := by decide +kernel

private theorem box27686_30_gram1776_run : box27686_30_gram1775_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_30_gram1776_run0 :=
  box27686_30_gram1776_run0_eq

def box27686_30_gram1776 : Tree 12 := .close 1 0x3271
private theorem box27686_30_gram1776_checked : box27686_30_gram1776.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1775_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1776_run (by decide +kernel)

private def box27686_30_gram1777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1775_right.bind (run row27686Orientation.signs 32 0x61a58043a62184a061a5804384a08043a62184a0804384a061a58043a62184a061a5804384a0804384a0804384a084934031a62198404351403184a061a58493a073547143517051a621a321984084a7807375a154a1a4714371a271973187317031))).map Grid.toRows)
private def box27686_30_gram1777_run0 : Option (Grid 12) := box27686_30_gram1777_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1777_run0_eq : (box27686_30_gram1775_right.bind (run row27686Orientation.signs 32 0x61a58043a62184a061a5804384a08043a62184a0804384a061a58043a62184a061a5804384a0804384a0804384a084934031a62198404351403184a061a58493a073547143517051a621a321984084a7807375a154a1a4714371a271973187317031)) = box27686_30_gram1777_run0 := by decide +kernel

private def box27686_30_gram1777_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1777_run0.bind (run row27686Orientation.signs 17 0x61a58043a62184a061a5804384a08043a62184a0804384a061a58043a62184a061a5))).map Grid.toRows)
private def box27686_30_gram1777_run32 : Option (Grid 12) := box27686_30_gram1777_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1777_run32_eq : (box27686_30_gram1777_run0.bind (run row27686Orientation.signs 17 0x61a58043a62184a061a5804384a08043a62184a0804384a061a58043a62184a061a5)) = box27686_30_gram1777_run32 := by decide +kernel

private theorem box27686_30_gram1777_run : box27686_30_gram1775_right.bind (run row27686Orientation.signs 49 0x61a58043a62184a061a5804384a08043a62184a0804384a061a58043a62184a061a5804384a0804384a0804384a084934031a62198404351403184a061a58493a073547143517051a621a321984084a7807375a154a1a4714371a271973187317031) = box27686_30_gram1777_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x61a58043a62184a061a5804384a08043a62184a0804384a061a58043a62184a061a5804384a0804384a0804384a084934031a62198404351403184a061a58493a073547143517051a621a321984084a7807375a154a1a4714371a271973187317031 box27686_30_gram1777_run0_eq (box27686_30_gram1777_run32_eq)

private def box27686_30_gram1777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1777_run32 0 0 3 7 (103929748701853) false).map Grid.toRows)
private def box27686_30_gram1777_left : Option (Grid 12) := box27686_30_gram1777_leftRows.map Grid.ofRows
private theorem box27686_30_gram1777_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1777_run32 0 0 3 7 (103929748701853) false = box27686_30_gram1777_left := by decide +kernel

private def box27686_30_gram1777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1777_run32 0 0 3 7 (103929748701853) true).map Grid.toRows)
private def box27686_30_gram1777_right : Option (Grid 12) := box27686_30_gram1777_rightRows.map Grid.ofRows
private theorem box27686_30_gram1777_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1777_run32 0 0 3 7 (103929748701853) true = box27686_30_gram1777_right := by decide +kernel

private def box27686_30_gram1778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1777_left.bind (run row27686Orientation.signs 32 0x108381a280a2826186b996b898b682739671862187a082a0984086b996b861a580739671a6218621762187a084a082a08490984086b996b861a5807398439671a621862187a084a082a09840974061a59173a07380737031a621762187a0))).map Grid.toRows)
private def box27686_30_gram1778_run0 : Option (Grid 12) := box27686_30_gram1778_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1778_run0_eq : (box27686_30_gram1777_left.bind (run row27686Orientation.signs 32 0x108381a280a2826186b996b898b682739671862187a082a0984086b996b861a580739671a6218621762187a084a082a08490984086b996b861a5807398439671a621862187a084a082a09840974061a59173a07380737031a621762187a0)) = box27686_30_gram1778_run0 := by decide +kernel

private def box27686_30_gram1778_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1778_run0.bind (run row27686Orientation.signs 15 0x108381a280a2826186b996b898b682739671862187a082a0984086b996b8))).map Grid.toRows)
private def box27686_30_gram1778_run32 : Option (Grid 12) := box27686_30_gram1778_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1778_run32_eq : (box27686_30_gram1778_run0.bind (run row27686Orientation.signs 15 0x108381a280a2826186b996b898b682739671862187a082a0984086b996b8)) = box27686_30_gram1778_run32 := by decide +kernel

private theorem box27686_30_gram1778_run : box27686_30_gram1777_left.bind (run row27686Orientation.signs 47 0x108381a280a2826186b996b898b682739671862187a082a0984086b996b861a580739671a6218621762187a084a082a08490984086b996b861a5807398439671a621862187a084a082a09840974061a59173a07380737031a621762187a0) = box27686_30_gram1778_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x108381a280a2826186b996b898b682739671862187a082a0984086b996b861a580739671a6218621762187a084a082a08490984086b996b861a5807398439671a621862187a084a082a09840974061a59173a07380737031a621762187a0 box27686_30_gram1778_run0_eq (box27686_30_gram1778_run32_eq)

def box27686_30_gram1778 : Tree 12 := .close 47 0x108381a280a2826186b996b898b682739671862187a082a0984086b996b861a580739671a6218621762187a084a082a08490984086b996b861a5807398439671a621862187a084a082a09840974061a59173a07380737031a621762187a0
private theorem box27686_30_gram1778_checked : box27686_30_gram1778.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1777_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1778_run (by decide +kernel)

private def box27686_30_gram1779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1777_right.bind (run row27686Orientation.signs 4 0x71a5713232717531))).map Grid.toRows)
private def box27686_30_gram1779_run0 : Option (Grid 12) := box27686_30_gram1779_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1779_run0_eq : (box27686_30_gram1777_right.bind (run row27686Orientation.signs 4 0x71a5713232717531)) = box27686_30_gram1779_run0 := by decide +kernel

private theorem box27686_30_gram1779_run : box27686_30_gram1777_right.bind (run row27686Orientation.signs 4 0x71a5713232717531) = box27686_30_gram1779_run0 :=
  box27686_30_gram1779_run0_eq

def box27686_30_gram1779 : Tree 12 := .close 4 0x71a5713232717531
private theorem box27686_30_gram1779_checked : box27686_30_gram1779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1777_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1779_run (by decide +kernel)

def box27686_30_gram1777 : Tree 12 := .split 49 0x61a58043a62184a061a5804384a08043a62184a0804384a061a58043a62184a061a5804384a0804384a0804384a084934031a62198404351403184a061a58493a073547143517051a621a321984084a7807375a154a1a4714371a271973187317031 3 7 (103929748701853) box27686_30_gram1778 box27686_30_gram1779
private theorem box27686_30_gram1777_checked : box27686_30_gram1777.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1775_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1777_run box27686_30_gram1777_left_eq box27686_30_gram1777_right_eq box27686_30_gram1778_checked box27686_30_gram1779_checked

def box27686_30_gram1775 : Tree 12 := .split 4 0x61736320a0516021 1 7 (-89832406992420) box27686_30_gram1776 box27686_30_gram1777
private theorem box27686_30_gram1775_checked : box27686_30_gram1775.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1771_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1775_run box27686_30_gram1775_left_eq box27686_30_gram1775_right_eq box27686_30_gram1776_checked box27686_30_gram1777_checked

def box27686_30_gram1771 : Tree 12 := .split 16 0x502121303210827371327032213032102130321082302130a273327176517531 1 10 (97240534856990) box27686_30_gram1772 box27686_30_gram1775
private theorem box27686_30_gram1771_checked : box27686_30_gram1771.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1735_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1771_run box27686_30_gram1771_left_eq box27686_30_gram1771_right_eq box27686_30_gram1772_checked box27686_30_gram1775_checked

def box27686_30_gram1735 : Tree 12 := .split 3 0x321021303271 3 7 (92198149702507) box27686_30_gram1736 box27686_30_gram1771
theorem box27686_30_gram1735_checked : box27686_30_gram1735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1734_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1735_run box27686_30_gram1735_left_eq box27686_30_gram1735_right_eq box27686_30_gram1736_checked box27686_30_gram1771_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
