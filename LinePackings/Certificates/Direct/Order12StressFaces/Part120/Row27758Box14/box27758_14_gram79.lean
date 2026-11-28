module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box14.Bounds

/-! # Gram checks for row 27758 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_14_gram79_run : box27758_14_gram65_right.bind (run row27758Orientation.signs 0 0x0) = box27758_14_gram65_right :=
  run_from_zero row27758Orientation.signs 0 box27758_14_gram65_right

private def box27758_14_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram65_right 0 0 4 6 (-54794006694653) false).map Grid.toRows)
private def box27758_14_gram79_left : Option (Grid 12) := box27758_14_gram79_leftRows.map Grid.ofRows
private theorem box27758_14_gram79_left_eq : splitChild? row27758Orientation.signs box27758_14_gram65_right 0 0 4 6 (-54794006694653) false = box27758_14_gram79_left := by decide +kernel

private def box27758_14_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram65_right 0 0 4 6 (-54794006694653) true).map Grid.toRows)
private def box27758_14_gram79_right : Option (Grid 12) := box27758_14_gram79_rightRows.map Grid.ofRows
private theorem box27758_14_gram79_right_eq : splitChild? row27758Orientation.signs box27758_14_gram65_right 0 0 4 6 (-54794006694653) true = box27758_14_gram79_right := by decide +kernel

private theorem box27758_14_gram80_run : box27758_14_gram79_left.bind (run row27758Orientation.signs 0 0x0) = box27758_14_gram79_left :=
  run_from_zero row27758Orientation.signs 0 box27758_14_gram79_left

private def box27758_14_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram79_left 0 0 1 9 (114170199645943) false).map Grid.toRows)
private def box27758_14_gram80_left : Option (Grid 12) := box27758_14_gram80_leftRows.map Grid.ofRows
private theorem box27758_14_gram80_left_eq : splitChild? row27758Orientation.signs box27758_14_gram79_left 0 0 1 9 (114170199645943) false = box27758_14_gram80_left := by decide +kernel

private def box27758_14_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram79_left 0 0 1 9 (114170199645943) true).map Grid.toRows)
private def box27758_14_gram80_right : Option (Grid 12) := box27758_14_gram80_rightRows.map Grid.ofRows
private theorem box27758_14_gram80_right_eq : splitChild? row27758Orientation.signs box27758_14_gram79_left 0 0 1 9 (114170199645943) true = box27758_14_gram80_right := by decide +kernel

private def box27758_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram80_left.bind (run row27758Orientation.signs 2 0x53414391))).map Grid.toRows)
private def box27758_14_gram81_run0 : Option (Grid 12) := box27758_14_gram81_run0Rows.map Grid.ofRows
private theorem box27758_14_gram81_run0_eq : (box27758_14_gram80_left.bind (run row27758Orientation.signs 2 0x53414391)) = box27758_14_gram81_run0 := by decide +kernel

private theorem box27758_14_gram81_run : box27758_14_gram80_left.bind (run row27758Orientation.signs 2 0x53414391) = box27758_14_gram81_run0 :=
  box27758_14_gram81_run0_eq

private def box27758_14_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram81_run0 0 0 4 6 (-65832250626643) false).map Grid.toRows)
private def box27758_14_gram81_left : Option (Grid 12) := box27758_14_gram81_leftRows.map Grid.ofRows
private theorem box27758_14_gram81_left_eq : splitChild? row27758Orientation.signs box27758_14_gram81_run0 0 0 4 6 (-65832250626643) false = box27758_14_gram81_left := by decide +kernel

private def box27758_14_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram81_run0 0 0 4 6 (-65832250626643) true).map Grid.toRows)
private def box27758_14_gram81_right : Option (Grid 12) := box27758_14_gram81_rightRows.map Grid.ofRows
private theorem box27758_14_gram81_right_eq : splitChild? row27758Orientation.signs box27758_14_gram81_run0 0 0 4 6 (-65832250626643) true = box27758_14_gram81_right := by decide +kernel

private theorem box27758_14_gram82_run : box27758_14_gram81_left.bind (run row27758Orientation.signs 0 0x0) = box27758_14_gram81_left :=
  run_from_zero row27758Orientation.signs 0 box27758_14_gram81_left

private def box27758_14_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram81_left 0 0 1 9 (104654277436287) false).map Grid.toRows)
private def box27758_14_gram82_left : Option (Grid 12) := box27758_14_gram82_leftRows.map Grid.ofRows
private theorem box27758_14_gram82_left_eq : splitChild? row27758Orientation.signs box27758_14_gram81_left 0 0 1 9 (104654277436287) false = box27758_14_gram82_left := by decide +kernel

private def box27758_14_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram81_left 0 0 1 9 (104654277436287) true).map Grid.toRows)
private def box27758_14_gram82_right : Option (Grid 12) := box27758_14_gram82_rightRows.map Grid.ofRows
private theorem box27758_14_gram82_right_eq : splitChild? row27758Orientation.signs box27758_14_gram81_left 0 0 1 9 (104654277436287) true = box27758_14_gram82_right := by decide +kernel

private def box27758_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram82_left.bind (run row27758Orientation.signs 32 0x40a5a0858593a0628091a841a4509540a16565745091a06165407620709460949764a164a154705490537591534140317620a49561947094609484938193439150914091974195419031))).map Grid.toRows)
private def box27758_14_gram83_run0 : Option (Grid 12) := box27758_14_gram83_run0Rows.map Grid.ofRows
private theorem box27758_14_gram83_run0_eq : (box27758_14_gram82_left.bind (run row27758Orientation.signs 32 0x40a5a0858593a0628091a841a4509540a16565745091a06165407620709460949764a164a154705490537591534140317620a49561947094609484938193439150914091974195419031)) = box27758_14_gram83_run0 := by decide +kernel

private def box27758_14_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram83_run0.bind (run row27758Orientation.signs 5 0x40a5a0858593a0628091))).map Grid.toRows)
private def box27758_14_gram83_run32 : Option (Grid 12) := box27758_14_gram83_run32Rows.map Grid.ofRows
private theorem box27758_14_gram83_run32_eq : (box27758_14_gram83_run0.bind (run row27758Orientation.signs 5 0x40a5a0858593a0628091)) = box27758_14_gram83_run32 := by decide +kernel

private theorem box27758_14_gram83_run : box27758_14_gram82_left.bind (run row27758Orientation.signs 37 0x40a5a0858593a0628091a841a4509540a16565745091a06165407620709460949764a164a154705490537591534140317620a49561947094609484938193439150914091974195419031) = box27758_14_gram83_run32 :=
  run_from_eq row27758Orientation.signs 32 5 0x40a5a0858593a0628091a841a4509540a16565745091a06165407620709460949764a164a154705490537591534140317620a49561947094609484938193439150914091974195419031 box27758_14_gram83_run0_eq (box27758_14_gram83_run32_eq)

def box27758_14_gram83 : Tree 12 := .close 37 0x40a5a0858593a0628091a841a4509540a16565745091a06165407620709460949764a164a154705490537591534140317620a49561947094609484938193439150914091974195419031
private theorem box27758_14_gram83_checked : box27758_14_gram83.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram82_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram83_run (by decide +kernel)

private def box27758_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram82_right.bind (run row27758Orientation.signs 32 0x9853534143509510531085ba50a660a540a5a085b584859380915091a861a061a841a45095406540a1659053a0625091a0619540654086946094a164a15490538491509153414031a4956194819390535391439150919541))).map Grid.toRows)
private def box27758_14_gram84_run0 : Option (Grid 12) := box27758_14_gram84_run0Rows.map Grid.ofRows
private theorem box27758_14_gram84_run0_eq : (box27758_14_gram82_right.bind (run row27758Orientation.signs 32 0x9853534143509510531085ba50a660a540a5a085b584859380915091a861a061a841a45095406540a1659053a0625091a0619540654086946094a164a15490538491509153414031a4956194819390535391439150919541)) = box27758_14_gram84_run0 := by decide +kernel

private def box27758_14_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram84_run0.bind (run row27758Orientation.signs 12 0x9853534143509510531085ba50a660a540a5a085b5848593))).map Grid.toRows)
private def box27758_14_gram84_run32 : Option (Grid 12) := box27758_14_gram84_run32Rows.map Grid.ofRows
private theorem box27758_14_gram84_run32_eq : (box27758_14_gram84_run0.bind (run row27758Orientation.signs 12 0x9853534143509510531085ba50a660a540a5a085b5848593)) = box27758_14_gram84_run32 := by decide +kernel

private theorem box27758_14_gram84_run : box27758_14_gram82_right.bind (run row27758Orientation.signs 44 0x9853534143509510531085ba50a660a540a5a085b584859380915091a861a061a841a45095406540a1659053a0625091a0619540654086946094a164a15490538491509153414031a4956194819390535391439150919541) = box27758_14_gram84_run32 :=
  run_from_eq row27758Orientation.signs 32 12 0x9853534143509510531085ba50a660a540a5a085b584859380915091a861a061a841a45095406540a1659053a0625091a0619540654086946094a164a15490538491509153414031a4956194819390535391439150919541 box27758_14_gram84_run0_eq (box27758_14_gram84_run32_eq)

def box27758_14_gram84 : Tree 12 := .close 44 0x9853534143509510531085ba50a660a540a5a085b584859380915091a861a061a841a45095406540a1659053a0625091a0619540654086946094a164a15490538491509153414031a4956194819390535391439150919541
private theorem box27758_14_gram84_checked : box27758_14_gram84.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram82_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram84_run (by decide +kernel)

def box27758_14_gram82 : Tree 12 := .split 0 0x0 1 9 (104654277436287) box27758_14_gram83 box27758_14_gram84
private theorem box27758_14_gram82_checked : box27758_14_gram82.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram81_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram82_run box27758_14_gram82_left_eq box27758_14_gram82_right_eq box27758_14_gram83_checked box27758_14_gram84_checked

private theorem box27758_14_gram85_run : box27758_14_gram81_right.bind (run row27758Orientation.signs 0 0x0) = box27758_14_gram81_right :=
  run_from_zero row27758Orientation.signs 0 box27758_14_gram81_right

private def box27758_14_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram81_right 0 0 1 9 (104654277436287) false).map Grid.toRows)
private def box27758_14_gram85_left : Option (Grid 12) := box27758_14_gram85_leftRows.map Grid.ofRows
private theorem box27758_14_gram85_left_eq : splitChild? row27758Orientation.signs box27758_14_gram81_right 0 0 1 9 (104654277436287) false = box27758_14_gram85_left := by decide +kernel

private def box27758_14_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram81_right 0 0 1 9 (104654277436287) true).map Grid.toRows)
private def box27758_14_gram85_right : Option (Grid 12) := box27758_14_gram85_rightRows.map Grid.ofRows
private theorem box27758_14_gram85_right_eq : splitChild? row27758Orientation.signs box27758_14_gram81_right 0 0 1 9 (104654277436287) true = box27758_14_gram85_right := by decide +kernel

private def box27758_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram85_left.bind (run row27758Orientation.signs 29 0x40a5a085a0848593a062a841a4509540a16580915091a06165406094a1549053a062849153414031a49561946094819343915091409195419031))).map Grid.toRows)
private def box27758_14_gram86_run0 : Option (Grid 12) := box27758_14_gram86_run0Rows.map Grid.ofRows
private theorem box27758_14_gram86_run0_eq : (box27758_14_gram85_left.bind (run row27758Orientation.signs 29 0x40a5a085a0848593a062a841a4509540a16580915091a06165406094a1549053a062849153414031a49561946094819343915091409195419031)) = box27758_14_gram86_run0 := by decide +kernel

private theorem box27758_14_gram86_run : box27758_14_gram85_left.bind (run row27758Orientation.signs 29 0x40a5a085a0848593a062a841a4509540a16580915091a06165406094a1549053a062849153414031a49561946094819343915091409195419031) = box27758_14_gram86_run0 :=
  box27758_14_gram86_run0_eq

def box27758_14_gram86 : Tree 12 := .close 29 0x40a5a085a0848593a062a841a4509540a16580915091a06165406094a1549053a062849153414031a49561946094819343915091409195419031
private theorem box27758_14_gram86_checked : box27758_14_gram86.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram85_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram86_run (by decide +kernel)

private def box27758_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram85_right.bind (run row27758Orientation.signs 25 0x60a5a085a0848091a061a841a450a16585939053a062a06165406094a1544031a49561948493819353914391509195419031))).map Grid.toRows)
private def box27758_14_gram87_run0 : Option (Grid 12) := box27758_14_gram87_run0Rows.map Grid.ofRows
private theorem box27758_14_gram87_run0_eq : (box27758_14_gram85_right.bind (run row27758Orientation.signs 25 0x60a5a085a0848091a061a841a450a16585939053a062a06165406094a1544031a49561948493819353914391509195419031)) = box27758_14_gram87_run0 := by decide +kernel

private theorem box27758_14_gram87_run : box27758_14_gram85_right.bind (run row27758Orientation.signs 25 0x60a5a085a0848091a061a841a450a16585939053a062a06165406094a1544031a49561948493819353914391509195419031) = box27758_14_gram87_run0 :=
  box27758_14_gram87_run0_eq

def box27758_14_gram87 : Tree 12 := .close 25 0x60a5a085a0848091a061a841a450a16585939053a062a06165406094a1544031a49561948493819353914391509195419031
private theorem box27758_14_gram87_checked : box27758_14_gram87.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram85_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram87_run (by decide +kernel)

def box27758_14_gram85 : Tree 12 := .split 0 0x0 1 9 (104654277436287) box27758_14_gram86 box27758_14_gram87
private theorem box27758_14_gram85_checked : box27758_14_gram85.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram81_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram85_run box27758_14_gram85_left_eq box27758_14_gram85_right_eq box27758_14_gram86_checked box27758_14_gram87_checked

def box27758_14_gram81 : Tree 12 := .split 2 0x53414391 4 6 (-65832250626643) box27758_14_gram82 box27758_14_gram85
private theorem box27758_14_gram81_checked : box27758_14_gram81.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram80_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram81_run box27758_14_gram81_left_eq box27758_14_gram81_right_eq box27758_14_gram82_checked box27758_14_gram85_checked

private def box27758_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram80_right.bind (run row27758Orientation.signs 4 0x4031439150919031))).map Grid.toRows)
private def box27758_14_gram88_run0 : Option (Grid 12) := box27758_14_gram88_run0Rows.map Grid.ofRows
private theorem box27758_14_gram88_run0_eq : (box27758_14_gram80_right.bind (run row27758Orientation.signs 4 0x4031439150919031)) = box27758_14_gram88_run0 := by decide +kernel

private theorem box27758_14_gram88_run : box27758_14_gram80_right.bind (run row27758Orientation.signs 4 0x4031439150919031) = box27758_14_gram88_run0 :=
  box27758_14_gram88_run0_eq

private def box27758_14_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram88_run0 0 0 4 6 (-65832250626643) false).map Grid.toRows)
private def box27758_14_gram88_left : Option (Grid 12) := box27758_14_gram88_leftRows.map Grid.ofRows
private theorem box27758_14_gram88_left_eq : splitChild? row27758Orientation.signs box27758_14_gram88_run0 0 0 4 6 (-65832250626643) false = box27758_14_gram88_left := by decide +kernel

private def box27758_14_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram88_run0 0 0 4 6 (-65832250626643) true).map Grid.toRows)
private def box27758_14_gram88_right : Option (Grid 12) := box27758_14_gram88_rightRows.map Grid.ofRows
private theorem box27758_14_gram88_right_eq : splitChild? row27758Orientation.signs box27758_14_gram88_run0 0 0 4 6 (-65832250626643) true = box27758_14_gram88_right := by decide +kernel

private def box27758_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram88_left.bind (run row27758Orientation.signs 2 0x65406094))).map Grid.toRows)
private def box27758_14_gram89_run0 : Option (Grid 12) := box27758_14_gram89_run0Rows.map Grid.ofRows
private theorem box27758_14_gram89_run0_eq : (box27758_14_gram88_left.bind (run row27758Orientation.signs 2 0x65406094)) = box27758_14_gram89_run0 := by decide +kernel

private theorem box27758_14_gram89_run : box27758_14_gram88_left.bind (run row27758Orientation.signs 2 0x65406094) = box27758_14_gram89_run0 :=
  box27758_14_gram89_run0_eq

private def box27758_14_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram89_run0 0 0 1 9 (123686121855599) false).map Grid.toRows)
private def box27758_14_gram89_left : Option (Grid 12) := box27758_14_gram89_leftRows.map Grid.ofRows
private theorem box27758_14_gram89_left_eq : splitChild? row27758Orientation.signs box27758_14_gram89_run0 0 0 1 9 (123686121855599) false = box27758_14_gram89_left := by decide +kernel

private def box27758_14_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram89_run0 0 0 1 9 (123686121855599) true).map Grid.toRows)
private def box27758_14_gram89_right : Option (Grid 12) := box27758_14_gram89_rightRows.map Grid.ofRows
private theorem box27758_14_gram89_right_eq : splitChild? row27758Orientation.signs box27758_14_gram89_run0 0 0 1 9 (123686121855599) true = box27758_14_gram89_right := by decide +kernel

private def box27758_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram89_left.bind (run row27758Orientation.signs 26 0x409660a5a085a084a061a841a450a165a06280915091a06165406094a1548593905353414031a495619484938193439150919541))).map Grid.toRows)
private def box27758_14_gram90_run0 : Option (Grid 12) := box27758_14_gram90_run0Rows.map Grid.ofRows
private theorem box27758_14_gram90_run0_eq : (box27758_14_gram89_left.bind (run row27758Orientation.signs 26 0x409660a5a085a084a061a841a450a165a06280915091a06165406094a1548593905353414031a495619484938193439150919541)) = box27758_14_gram90_run0 := by decide +kernel

private theorem box27758_14_gram90_run : box27758_14_gram89_left.bind (run row27758Orientation.signs 26 0x409660a5a085a084a061a841a450a165a06280915091a06165406094a1548593905353414031a495619484938193439150919541) = box27758_14_gram90_run0 :=
  box27758_14_gram90_run0_eq

def box27758_14_gram90 : Tree 12 := .close 26 0x409660a5a085a084a061a841a450a165a06280915091a06165406094a1548593905353414031a495619484938193439150919541
private theorem box27758_14_gram90_checked : box27758_14_gram90.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram89_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram90_run (by decide +kernel)

private def box27758_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram89_right.bind (run row27758Orientation.signs 28 0x9154958185baa861a841a450a165b58485936593a062a061654153414031a495a16586946594639461946094849381934391509195419031))).map Grid.toRows)
private def box27758_14_gram91_run0 : Option (Grid 12) := box27758_14_gram91_run0Rows.map Grid.ofRows
private theorem box27758_14_gram91_run0_eq : (box27758_14_gram89_right.bind (run row27758Orientation.signs 28 0x9154958185baa861a841a450a165b58485936593a062a061654153414031a495a16586946594639461946094849381934391509195419031)) = box27758_14_gram91_run0 := by decide +kernel

private theorem box27758_14_gram91_run : box27758_14_gram89_right.bind (run row27758Orientation.signs 28 0x9154958185baa861a841a450a165b58485936593a062a061654153414031a495a16586946594639461946094849381934391509195419031) = box27758_14_gram91_run0 :=
  box27758_14_gram91_run0_eq

def box27758_14_gram91 : Tree 12 := .close 28 0x9154958185baa861a841a450a165b58485936593a062a061654153414031a495a16586946594639461946094849381934391509195419031
private theorem box27758_14_gram91_checked : box27758_14_gram91.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram89_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram91_run (by decide +kernel)

def box27758_14_gram89 : Tree 12 := .split 2 0x65406094 1 9 (123686121855599) box27758_14_gram90 box27758_14_gram91
private theorem box27758_14_gram89_checked : box27758_14_gram89.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram88_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram89_run box27758_14_gram89_left_eq box27758_14_gram89_right_eq box27758_14_gram90_checked box27758_14_gram91_checked

private def box27758_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram88_right.bind (run row27758Orientation.signs 13 0xa0616540a1656094659353415041403165404396639461946094))).map Grid.toRows)
private def box27758_14_gram92_run0 : Option (Grid 12) := box27758_14_gram92_run0Rows.map Grid.ofRows
private theorem box27758_14_gram92_run0_eq : (box27758_14_gram88_right.bind (run row27758Orientation.signs 13 0xa0616540a1656094659353415041403165404396639461946094)) = box27758_14_gram92_run0 := by decide +kernel

private theorem box27758_14_gram92_run : box27758_14_gram88_right.bind (run row27758Orientation.signs 13 0xa0616540a1656094659353415041403165404396639461946094) = box27758_14_gram92_run0 :=
  box27758_14_gram92_run0_eq

private def box27758_14_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram92_run0 0 0 1 9 (123686121855599) false).map Grid.toRows)
private def box27758_14_gram92_left : Option (Grid 12) := box27758_14_gram92_leftRows.map Grid.ofRows
private theorem box27758_14_gram92_left_eq : splitChild? row27758Orientation.signs box27758_14_gram92_run0 0 0 1 9 (123686121855599) false = box27758_14_gram92_left := by decide +kernel

private def box27758_14_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram92_run0 0 0 1 9 (123686121855599) true).map Grid.toRows)
private def box27758_14_gram92_right : Option (Grid 12) := box27758_14_gram92_rightRows.map Grid.ofRows
private theorem box27758_14_gram92_right_eq : splitChild? row27758Orientation.signs box27758_14_gram92_run0 0 0 1 9 (123686121855599) true = box27758_14_gram92_right := by decide +kernel

private def box27758_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram92_left.bind (run row27758Orientation.signs 32 0xa4818451a841a45085baa098a986a486a18686a5a165b584859365938091a861a061a84153414031a950a4506540a495a165869463946194a0648493819360534391509195419031))).map Grid.toRows)
private def box27758_14_gram93_run0 : Option (Grid 12) := box27758_14_gram93_run0Rows.map Grid.ofRows
private theorem box27758_14_gram93_run0_eq : (box27758_14_gram92_left.bind (run row27758Orientation.signs 32 0xa4818451a841a45085baa098a986a486a18686a5a165b584859365938091a861a061a84153414031a950a4506540a495a165869463946194a0648493819360534391509195419031)) = box27758_14_gram93_run0 := by decide +kernel

private def box27758_14_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram93_run0.bind (run row27758Orientation.signs 4 0xa4818451a841a450))).map Grid.toRows)
private def box27758_14_gram93_run32 : Option (Grid 12) := box27758_14_gram93_run32Rows.map Grid.ofRows
private theorem box27758_14_gram93_run32_eq : (box27758_14_gram93_run0.bind (run row27758Orientation.signs 4 0xa4818451a841a450)) = box27758_14_gram93_run32 := by decide +kernel

private theorem box27758_14_gram93_run : box27758_14_gram92_left.bind (run row27758Orientation.signs 36 0xa4818451a841a45085baa098a986a486a18686a5a165b584859365938091a861a061a84153414031a950a4506540a495a165869463946194a0648493819360534391509195419031) = box27758_14_gram93_run32 :=
  run_from_eq row27758Orientation.signs 32 4 0xa4818451a841a45085baa098a986a486a18686a5a165b584859365938091a861a061a84153414031a950a4506540a495a165869463946194a0648493819360534391509195419031 box27758_14_gram93_run0_eq (box27758_14_gram93_run32_eq)

def box27758_14_gram93 : Tree 12 := .close 36 0xa4818451a841a45085baa098a986a486a18686a5a165b584859365938091a861a061a84153414031a950a4506540a495a165869463946194a0648493819360534391509195419031
private theorem box27758_14_gram93_checked : box27758_14_gram93.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram92_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram93_run (by decide +kernel)

private def box27758_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram92_right.bind (run row27758Orientation.signs 16 0x85a6869385936593a84165415341a495a1658694639461948493819343919541))).map Grid.toRows)
private def box27758_14_gram94_run0 : Option (Grid 12) := box27758_14_gram94_run0Rows.map Grid.ofRows
private theorem box27758_14_gram94_run0_eq : (box27758_14_gram92_right.bind (run row27758Orientation.signs 16 0x85a6869385936593a84165415341a495a1658694639461948493819343919541)) = box27758_14_gram94_run0 := by decide +kernel

private theorem box27758_14_gram94_run : box27758_14_gram92_right.bind (run row27758Orientation.signs 16 0x85a6869385936593a84165415341a495a1658694639461948493819343919541) = box27758_14_gram94_run0 :=
  box27758_14_gram94_run0_eq

def box27758_14_gram94 : Tree 12 := .close 16 0x85a6869385936593a84165415341a495a1658694639461948493819343919541
private theorem box27758_14_gram94_checked : box27758_14_gram94.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram92_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram94_run (by decide +kernel)

def box27758_14_gram92 : Tree 12 := .split 13 0xa0616540a1656094659353415041403165404396639461946094 1 9 (123686121855599) box27758_14_gram93 box27758_14_gram94
private theorem box27758_14_gram92_checked : box27758_14_gram92.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram88_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram92_run box27758_14_gram92_left_eq box27758_14_gram92_right_eq box27758_14_gram93_checked box27758_14_gram94_checked

def box27758_14_gram88 : Tree 12 := .split 4 0x4031439150919031 4 6 (-65832250626643) box27758_14_gram89 box27758_14_gram92
private theorem box27758_14_gram88_checked : box27758_14_gram88.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram80_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram88_run box27758_14_gram88_left_eq box27758_14_gram88_right_eq box27758_14_gram89_checked box27758_14_gram92_checked

def box27758_14_gram80 : Tree 12 := .split 0 0x0 1 9 (114170199645943) box27758_14_gram81 box27758_14_gram88
private theorem box27758_14_gram80_checked : box27758_14_gram80.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram79_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram80_run box27758_14_gram80_left_eq box27758_14_gram80_right_eq box27758_14_gram81_checked box27758_14_gram88_checked

private def box27758_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram79_right.bind (run row27758Orientation.signs 2 0x43969764))).map Grid.toRows)
private def box27758_14_gram95_run0 : Option (Grid 12) := box27758_14_gram95_run0Rows.map Grid.ofRows
private theorem box27758_14_gram95_run0_eq : (box27758_14_gram79_right.bind (run row27758Orientation.signs 2 0x43969764)) = box27758_14_gram95_run0 := by decide +kernel

private theorem box27758_14_gram95_run : box27758_14_gram79_right.bind (run row27758Orientation.signs 2 0x43969764) = box27758_14_gram95_run0 :=
  box27758_14_gram95_run0_eq

private def box27758_14_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram95_run0 0 0 1 9 (114170199645943) false).map Grid.toRows)
private def box27758_14_gram95_left : Option (Grid 12) := box27758_14_gram95_leftRows.map Grid.ofRows
private theorem box27758_14_gram95_left_eq : splitChild? row27758Orientation.signs box27758_14_gram95_run0 0 0 1 9 (114170199645943) false = box27758_14_gram95_left := by decide +kernel

private def box27758_14_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram95_run0 0 0 1 9 (114170199645943) true).map Grid.toRows)
private def box27758_14_gram95_right : Option (Grid 12) := box27758_14_gram95_rightRows.map Grid.ofRows
private theorem box27758_14_gram95_right_eq : splitChild? row27758Orientation.signs box27758_14_gram95_run0 0 0 1 9 (114170199645943) true = box27758_14_gram95_right := by decide +kernel

private def box27758_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram95_left.bind (run row27758Orientation.signs 22 0x213032505210213052a632506540521052a69053605395406540213060946593905353414031819343915091))).map Grid.toRows)
private def box27758_14_gram96_run0 : Option (Grid 12) := box27758_14_gram96_run0Rows.map Grid.ofRows
private theorem box27758_14_gram96_run0_eq : (box27758_14_gram95_left.bind (run row27758Orientation.signs 22 0x213032505210213052a632506540521052a69053605395406540213060946593905353414031819343915091)) = box27758_14_gram96_run0 := by decide +kernel

private theorem box27758_14_gram96_run : box27758_14_gram95_left.bind (run row27758Orientation.signs 22 0x213032505210213052a632506540521052a69053605395406540213060946593905353414031819343915091) = box27758_14_gram96_run0 :=
  box27758_14_gram96_run0_eq

private def box27758_14_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram96_run0 0 0 4 6 (-43755762762664) false).map Grid.toRows)
private def box27758_14_gram96_left : Option (Grid 12) := box27758_14_gram96_leftRows.map Grid.ofRows
private theorem box27758_14_gram96_left_eq : splitChild? row27758Orientation.signs box27758_14_gram96_run0 0 0 4 6 (-43755762762664) false = box27758_14_gram96_left := by decide +kernel

private def box27758_14_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram96_run0 0 0 4 6 (-43755762762664) true).map Grid.toRows)
private def box27758_14_gram96_right : Option (Grid 12) := box27758_14_gram96_rightRows.map Grid.ofRows
private theorem box27758_14_gram96_right_eq : splitChild? row27758Orientation.signs box27758_14_gram96_run0 0 0 4 6 (-43755762762664) true = box27758_14_gram96_right := by decide +kernel

private def box27758_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram96_left.bind (run row27758Orientation.signs 6 0xa061a1656540639461946094))).map Grid.toRows)
private def box27758_14_gram97_run0 : Option (Grid 12) := box27758_14_gram97_run0Rows.map Grid.ofRows
private theorem box27758_14_gram97_run0_eq : (box27758_14_gram96_left.bind (run row27758Orientation.signs 6 0xa061a1656540639461946094)) = box27758_14_gram97_run0 := by decide +kernel

private theorem box27758_14_gram97_run : box27758_14_gram96_left.bind (run row27758Orientation.signs 6 0xa061a1656540639461946094) = box27758_14_gram97_run0 :=
  box27758_14_gram97_run0_eq

private def box27758_14_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram97_run0 0 0 1 9 (104654277436287) false).map Grid.toRows)
private def box27758_14_gram97_left : Option (Grid 12) := box27758_14_gram97_leftRows.map Grid.ofRows
private theorem box27758_14_gram97_left_eq : splitChild? row27758Orientation.signs box27758_14_gram97_run0 0 0 1 9 (104654277436287) false = box27758_14_gram97_left := by decide +kernel

private def box27758_14_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram97_run0 0 0 1 9 (104654277436287) true).map Grid.toRows)
private def box27758_14_gram97_right : Option (Grid 12) := box27758_14_gram97_rightRows.map Grid.ofRows
private theorem box27758_14_gram97_right_eq : splitChild? row27758Orientation.signs box27758_14_gram97_run0 0 0 1 9 (104654277436287) true = box27758_14_gram97_right := by decide +kernel

private def box27758_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram97_left.bind (run row27758Orientation.signs 32 0x539885a686a5a8648593a841a4509540654085baa896a096a986a16586946094b5846593905384915091a061a841854153414031a950a4506540a495a165639461946094a06465938493819390536053539143915091409195419031))).map Grid.toRows)
private def box27758_14_gram98_run0 : Option (Grid 12) := box27758_14_gram98_run0Rows.map Grid.ofRows
private theorem box27758_14_gram98_run0_eq : (box27758_14_gram97_left.bind (run row27758Orientation.signs 32 0x539885a686a5a8648593a841a4509540654085baa896a096a986a16586946094b5846593905384915091a061a841854153414031a950a4506540a495a165639461946094a06465938493819390536053539143915091409195419031)) = box27758_14_gram98_run0 := by decide +kernel

private def box27758_14_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram98_run0.bind (run row27758Orientation.signs 14 0x539885a686a5a8648593a841a4509540654085baa896a096a986a165))).map Grid.toRows)
private def box27758_14_gram98_run32 : Option (Grid 12) := box27758_14_gram98_run32Rows.map Grid.ofRows
private theorem box27758_14_gram98_run32_eq : (box27758_14_gram98_run0.bind (run row27758Orientation.signs 14 0x539885a686a5a8648593a841a4509540654085baa896a096a986a165)) = box27758_14_gram98_run32 := by decide +kernel

private theorem box27758_14_gram98_run : box27758_14_gram97_left.bind (run row27758Orientation.signs 46 0x539885a686a5a8648593a841a4509540654085baa896a096a986a16586946094b5846593905384915091a061a841854153414031a950a4506540a495a165639461946094a06465938493819390536053539143915091409195419031) = box27758_14_gram98_run32 :=
  run_from_eq row27758Orientation.signs 32 14 0x539885a686a5a8648593a841a4509540654085baa896a096a986a16586946094b5846593905384915091a061a841854153414031a950a4506540a495a165639461946094a06465938493819390536053539143915091409195419031 box27758_14_gram98_run0_eq (box27758_14_gram98_run32_eq)

def box27758_14_gram98 : Tree 12 := .close 46 0x539885a686a5a8648593a841a4509540654085baa896a096a986a16586946094b5846593905384915091a061a841854153414031a950a4506540a495a165639461946094a06465938493819390536053539143915091409195419031
private theorem box27758_14_gram98_checked : box27758_14_gram98.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram97_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram98_run (by decide +kernel)

private def box27758_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram97_right.bind (run row27758Orientation.signs 17 0x85a6a8968694859365935341a950654063946094a064849360534391509140919541))).map Grid.toRows)
private def box27758_14_gram99_run0 : Option (Grid 12) := box27758_14_gram99_run0Rows.map Grid.ofRows
private theorem box27758_14_gram99_run0_eq : (box27758_14_gram97_right.bind (run row27758Orientation.signs 17 0x85a6a8968694859365935341a950654063946094a064849360534391509140919541)) = box27758_14_gram99_run0 := by decide +kernel

private theorem box27758_14_gram99_run : box27758_14_gram97_right.bind (run row27758Orientation.signs 17 0x85a6a8968694859365935341a950654063946094a064849360534391509140919541) = box27758_14_gram99_run0 :=
  box27758_14_gram99_run0_eq

def box27758_14_gram99 : Tree 12 := .close 17 0x85a6a8968694859365935341a950654063946094a064849360534391509140919541
private theorem box27758_14_gram99_checked : box27758_14_gram99.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram97_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram99_run (by decide +kernel)

def box27758_14_gram97 : Tree 12 := .split 6 0xa061a1656540639461946094 1 9 (104654277436287) box27758_14_gram98 box27758_14_gram99
private theorem box27758_14_gram97_checked : box27758_14_gram97.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram96_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram97_run box27758_14_gram97_left_eq box27758_14_gram97_right_eq box27758_14_gram98_checked box27758_14_gram99_checked

private def box27758_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram96_right.bind (run row27758Orientation.signs 32 0xa062a28121308296a165a0658694609461842184926465938493925360534281a06153415041403132506540213052a6439682964296a16586946394619460949253325065405210))).map Grid.toRows)
private def box27758_14_gram100_run0 : Option (Grid 12) := box27758_14_gram100_run0Rows.map Grid.ofRows
private theorem box27758_14_gram100_run0_eq : (box27758_14_gram96_right.bind (run row27758Orientation.signs 32 0xa062a28121308296a165a0658694609461842184926465938493925360534281a06153415041403132506540213052a6439682964296a16586946394619460949253325065405210)) = box27758_14_gram100_run0 := by decide +kernel

private def box27758_14_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram100_run0.bind (run row27758Orientation.signs 4 0xa062a28121308296))).map Grid.toRows)
private def box27758_14_gram100_run32 : Option (Grid 12) := box27758_14_gram100_run32Rows.map Grid.ofRows
private theorem box27758_14_gram100_run32_eq : (box27758_14_gram100_run0.bind (run row27758Orientation.signs 4 0xa062a28121308296)) = box27758_14_gram100_run32 := by decide +kernel

private theorem box27758_14_gram100_run : box27758_14_gram96_right.bind (run row27758Orientation.signs 36 0xa062a28121308296a165a0658694609461842184926465938493925360534281a06153415041403132506540213052a6439682964296a16586946394619460949253325065405210) = box27758_14_gram100_run32 :=
  run_from_eq row27758Orientation.signs 32 4 0xa062a28121308296a165a0658694609461842184926465938493925360534281a06153415041403132506540213052a6439682964296a16586946394619460949253325065405210 box27758_14_gram100_run0_eq (box27758_14_gram100_run32_eq)

def box27758_14_gram100 : Tree 12 := .close 36 0xa062a28121308296a165a0658694609461842184926465938493925360534281a06153415041403132506540213052a6439682964296a16586946394619460949253325065405210
private theorem box27758_14_gram100_checked : box27758_14_gram100.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram96_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram100_run (by decide +kernel)

def box27758_14_gram96 : Tree 12 := .split 22 0x213032505210213052a632506540521052a69053605395406540213060946593905353414031819343915091 4 6 (-43755762762664) box27758_14_gram97 box27758_14_gram100
private theorem box27758_14_gram96_checked : box27758_14_gram96.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram95_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram96_run box27758_14_gram96_left_eq box27758_14_gram96_right_eq box27758_14_gram97_checked box27758_14_gram100_checked

private def box27758_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram95_right.bind (run row27758Orientation.signs 32 0x9531539885a686948593a87195406540a16560946184659384939053605365438791534150414031619843968694639461946593849381935391439150919541))).map Grid.toRows)
private def box27758_14_gram101_run0 : Option (Grid 12) := box27758_14_gram101_run0Rows.map Grid.ofRows
private theorem box27758_14_gram101_run0_eq : (box27758_14_gram95_right.bind (run row27758Orientation.signs 32 0x9531539885a686948593a87195406540a16560946184659384939053605365438791534150414031619843968694639461946593849381935391439150919541)) = box27758_14_gram101_run0 := by decide +kernel

private theorem box27758_14_gram101_run : box27758_14_gram95_right.bind (run row27758Orientation.signs 32 0x9531539885a686948593a87195406540a16560946184659384939053605365438791534150414031619843968694639461946593849381935391439150919541) = box27758_14_gram101_run0 :=
  box27758_14_gram101_run0_eq

def box27758_14_gram101 : Tree 12 := .close 32 0x9531539885a686948593a87195406540a16560946184659384939053605365438791534150414031619843968694639461946593849381935391439150919541
private theorem box27758_14_gram101_checked : box27758_14_gram101.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram95_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram101_run (by decide +kernel)

def box27758_14_gram95 : Tree 12 := .split 2 0x43969764 1 9 (114170199645943) box27758_14_gram96 box27758_14_gram101
private theorem box27758_14_gram95_checked : box27758_14_gram95.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram79_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram95_run box27758_14_gram95_left_eq box27758_14_gram95_right_eq box27758_14_gram96_checked box27758_14_gram101_checked

def box27758_14_gram79 : Tree 12 := .split 0 0x0 4 6 (-54794006694653) box27758_14_gram80 box27758_14_gram95
theorem box27758_14_gram79_checked : box27758_14_gram79.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram65_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram79_run box27758_14_gram79_left_eq box27758_14_gram79_right_eq box27758_14_gram80_checked box27758_14_gram95_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
