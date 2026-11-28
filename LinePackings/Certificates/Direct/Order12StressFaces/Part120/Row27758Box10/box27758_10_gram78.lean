module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box10.Bounds

/-! # Gram checks for row 27758 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_10_gram78_run : box27758_10_gram28_right.bind (run row27758Orientation.signs 0 0x0) = box27758_10_gram28_right :=
  run_from_zero row27758Orientation.signs 0 box27758_10_gram28_right

private def box27758_10_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram28_right 0 0 4 6 (-73411554828950) false).map Grid.toRows)
private def box27758_10_gram78_left : Option (Grid 12) := box27758_10_gram78_leftRows.map Grid.ofRows
private theorem box27758_10_gram78_left_eq : splitChild? row27758Orientation.signs box27758_10_gram28_right 0 0 4 6 (-73411554828950) false = box27758_10_gram78_left := by decide +kernel

private def box27758_10_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram28_right 0 0 4 6 (-73411554828950) true).map Grid.toRows)
private def box27758_10_gram78_right : Option (Grid 12) := box27758_10_gram78_rightRows.map Grid.ofRows
private theorem box27758_10_gram78_right_eq : splitChild? row27758Orientation.signs box27758_10_gram28_right 0 0 4 6 (-73411554828950) true = box27758_10_gram78_right := by decide +kernel

private theorem box27758_10_gram79_run : box27758_10_gram78_left.bind (run row27758Orientation.signs 0 0x0) = box27758_10_gram78_left :=
  run_from_zero row27758Orientation.signs 0 box27758_10_gram78_left

private def box27758_10_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram78_left 0 0 1 9 (169246462665178) false).map Grid.toRows)
private def box27758_10_gram79_left : Option (Grid 12) := box27758_10_gram79_leftRows.map Grid.ofRows
private theorem box27758_10_gram79_left_eq : splitChild? row27758Orientation.signs box27758_10_gram78_left 0 0 1 9 (169246462665178) false = box27758_10_gram79_left := by decide +kernel

private def box27758_10_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram78_left 0 0 1 9 (169246462665178) true).map Grid.toRows)
private def box27758_10_gram79_right : Option (Grid 12) := box27758_10_gram79_rightRows.map Grid.ofRows
private theorem box27758_10_gram79_right_eq : splitChild? row27758Orientation.signs box27758_10_gram78_left 0 0 1 9 (169246462665178) true = box27758_10_gram79_right := by decide +kernel

private def box27758_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram79_left.bind (run row27758Orientation.signs 2 0x43818193))).map Grid.toRows)
private def box27758_10_gram80_run0 : Option (Grid 12) := box27758_10_gram80_run0Rows.map Grid.ofRows
private theorem box27758_10_gram80_run0_eq : (box27758_10_gram79_left.bind (run row27758Orientation.signs 2 0x43818193)) = box27758_10_gram80_run0 := by decide +kernel

private theorem box27758_10_gram80_run : box27758_10_gram79_left.bind (run row27758Orientation.signs 2 0x43818193) = box27758_10_gram80_run0 :=
  box27758_10_gram80_run0_eq

private def box27758_10_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram80_run0 0 0 4 6 (-95818242043254) false).map Grid.toRows)
private def box27758_10_gram80_left : Option (Grid 12) := box27758_10_gram80_leftRows.map Grid.ofRows
private theorem box27758_10_gram80_left_eq : splitChild? row27758Orientation.signs box27758_10_gram80_run0 0 0 4 6 (-95818242043254) false = box27758_10_gram80_left := by decide +kernel

private def box27758_10_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram80_run0 0 0 4 6 (-95818242043254) true).map Grid.toRows)
private def box27758_10_gram80_right : Option (Grid 12) := box27758_10_gram80_rightRows.map Grid.ofRows
private theorem box27758_10_gram80_right_eq : splitChild? row27758Orientation.signs box27758_10_gram80_run0 0 0 4 6 (-95818242043254) true = box27758_10_gram80_right := by decide +kernel

private theorem box27758_10_gram81_run : box27758_10_gram80_left.bind (run row27758Orientation.signs 0 0x0) = box27758_10_gram80_left :=
  run_from_zero row27758Orientation.signs 0 box27758_10_gram80_left

private def box27758_10_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram80_left 0 0 1 9 (149943854940380) false).map Grid.toRows)
private def box27758_10_gram81_left : Option (Grid 12) := box27758_10_gram81_leftRows.map Grid.ofRows
private theorem box27758_10_gram81_left_eq : splitChild? row27758Orientation.signs box27758_10_gram80_left 0 0 1 9 (149943854940380) false = box27758_10_gram81_left := by decide +kernel

private def box27758_10_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram80_left 0 0 1 9 (149943854940380) true).map Grid.toRows)
private def box27758_10_gram81_right : Option (Grid 12) := box27758_10_gram81_rightRows.map Grid.ofRows
private theorem box27758_10_gram81_right_eq : splitChild? row27758Orientation.signs box27758_10_gram80_left 0 0 1 9 (149943854940380) true = box27758_10_gram81_right := by decide +kernel

private def box27758_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram81_left.bind (run row27758Orientation.signs 14 0x76207062609443817081874153414031819380434391509195419031))).map Grid.toRows)
private def box27758_10_gram82_run0 : Option (Grid 12) := box27758_10_gram82_run0Rows.map Grid.ofRows
private theorem box27758_10_gram82_run0_eq : (box27758_10_gram81_left.bind (run row27758Orientation.signs 14 0x76207062609443817081874153414031819380434391509195419031)) = box27758_10_gram82_run0 := by decide +kernel

private theorem box27758_10_gram82_run : box27758_10_gram81_left.bind (run row27758Orientation.signs 14 0x76207062609443817081874153414031819380434391509195419031) = box27758_10_gram82_run0 :=
  box27758_10_gram82_run0_eq

private def box27758_10_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram82_run0 0 0 4 6 (-107021585650406) false).map Grid.toRows)
private def box27758_10_gram82_left : Option (Grid 12) := box27758_10_gram82_leftRows.map Grid.ofRows
private theorem box27758_10_gram82_left_eq : splitChild? row27758Orientation.signs box27758_10_gram82_run0 0 0 4 6 (-107021585650406) false = box27758_10_gram82_left := by decide +kernel

private def box27758_10_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram82_run0 0 0 4 6 (-107021585650406) true).map Grid.toRows)
private def box27758_10_gram82_right : Option (Grid 12) := box27758_10_gram82_rightRows.map Grid.ofRows
private theorem box27758_10_gram82_right_eq : splitChild? row27758Orientation.signs box27758_10_gram82_run0 0 0 4 6 (-107021585650406) true = box27758_10_gram82_right := by decide +kernel

private def box27758_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram82_left.bind (run row27758Orientation.signs 19 0xa461a1657194657497647364762075949764a164705470627641762121607594619460949764))).map Grid.toRows)
private def box27758_10_gram83_run0 : Option (Grid 12) := box27758_10_gram83_run0Rows.map Grid.ofRows
private theorem box27758_10_gram83_run0_eq : (box27758_10_gram82_left.bind (run row27758Orientation.signs 19 0xa461a1657194657497647364762075949764a164705470627641762121607594619460949764)) = box27758_10_gram83_run0 := by decide +kernel

private theorem box27758_10_gram83_run : box27758_10_gram82_left.bind (run row27758Orientation.signs 19 0xa461a1657194657497647364762075949764a164705470627641762121607594619460949764) = box27758_10_gram83_run0 :=
  box27758_10_gram83_run0_eq

private def box27758_10_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram83_run0 0 0 1 9 (140292551077981) false).map Grid.toRows)
private def box27758_10_gram83_left : Option (Grid 12) := box27758_10_gram83_leftRows.map Grid.ofRows
private theorem box27758_10_gram83_left_eq : splitChild? row27758Orientation.signs box27758_10_gram83_run0 0 0 1 9 (140292551077981) false = box27758_10_gram83_left := by decide +kernel

private def box27758_10_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram83_run0 0 0 1 9 (140292551077981) true).map Grid.toRows)
private def box27758_10_gram83_right : Option (Grid 12) := box27758_10_gram83_rightRows.map Grid.ofRows
private theorem box27758_10_gram83_right_eq : splitChild? row27758Orientation.signs box27758_10_gram83_run0 0 0 1 9 (140292551077981) true = box27758_10_gram83_right := by decide +kernel

private def box27758_10_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram83_left.bind (run row27758Orientation.signs 9 0x705470627641403161946094439150919031))).map Grid.toRows)
private def box27758_10_gram84_run0 : Option (Grid 12) := box27758_10_gram84_run0Rows.map Grid.ofRows
private theorem box27758_10_gram84_run0_eq : (box27758_10_gram83_left.bind (run row27758Orientation.signs 9 0x705470627641403161946094439150919031)) = box27758_10_gram84_run0 := by decide +kernel

private theorem box27758_10_gram84_run : box27758_10_gram83_left.bind (run row27758Orientation.signs 9 0x705470627641403161946094439150919031) = box27758_10_gram84_run0 :=
  box27758_10_gram84_run0_eq

def box27758_10_gram84 : Tree 12 := .close 9 0x705470627641403161946094439150919031
private theorem box27758_10_gram84_checked : box27758_10_gram84.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram83_left = true :=
  Tree.checkToFrom_close_eq box27758_10_gram84_run (by decide +kernel)

private def box27758_10_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram83_right.bind (run row27758Orientation.signs 22 0x85bab574a84185417590b480a16565946194849381938093b0738043b0727391439170915091974195419031))).map Grid.toRows)
private def box27758_10_gram85_run0 : Option (Grid 12) := box27758_10_gram85_run0Rows.map Grid.ofRows
private theorem box27758_10_gram85_run0_eq : (box27758_10_gram83_right.bind (run row27758Orientation.signs 22 0x85bab574a84185417590b480a16565946194849381938093b0738043b0727391439170915091974195419031)) = box27758_10_gram85_run0 := by decide +kernel

private theorem box27758_10_gram85_run : box27758_10_gram83_right.bind (run row27758Orientation.signs 22 0x85bab574a84185417590b480a16565946194849381938093b0738043b0727391439170915091974195419031) = box27758_10_gram85_run0 :=
  box27758_10_gram85_run0_eq

def box27758_10_gram85 : Tree 12 := .close 22 0x85bab574a84185417590b480a16565946194849381938093b0738043b0727391439170915091974195419031
private theorem box27758_10_gram85_checked : box27758_10_gram85.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram83_right = true :=
  Tree.checkToFrom_close_eq box27758_10_gram85_run (by decide +kernel)

def box27758_10_gram83 : Tree 12 := .split 19 0xa461a1657194657497647364762075949764a164705470627641762121607594619460949764 1 9 (140292551077981) box27758_10_gram84 box27758_10_gram85
private theorem box27758_10_gram83_checked : box27758_10_gram83.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram82_left = true :=
  Tree.checkToFrom_split_eq box27758_10_gram83_run box27758_10_gram83_left_eq box27758_10_gram83_right_eq box27758_10_gram84_checked box27758_10_gram85_checked

private def box27758_10_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram82_right.bind (run row27758Orientation.signs 1 0x9764))).map Grid.toRows)
private def box27758_10_gram86_run0 : Option (Grid 12) := box27758_10_gram86_run0Rows.map Grid.ofRows
private theorem box27758_10_gram86_run0_eq : (box27758_10_gram82_right.bind (run row27758Orientation.signs 1 0x9764)) = box27758_10_gram86_run0 := by decide +kernel

private theorem box27758_10_gram86_run : box27758_10_gram82_right.bind (run row27758Orientation.signs 1 0x9764) = box27758_10_gram86_run0 :=
  box27758_10_gram86_run0_eq

private def box27758_10_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram86_run0 0 0 1 9 (140292551077981) false).map Grid.toRows)
private def box27758_10_gram86_left : Option (Grid 12) := box27758_10_gram86_leftRows.map Grid.ofRows
private theorem box27758_10_gram86_left_eq : splitChild? row27758Orientation.signs box27758_10_gram86_run0 0 0 1 9 (140292551077981) false = box27758_10_gram86_left := by decide +kernel

private def box27758_10_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram86_run0 0 0 1 9 (140292551077981) true).map Grid.toRows)
private def box27758_10_gram86_right : Option (Grid 12) := box27758_10_gram86_rightRows.map Grid.ofRows
private theorem box27758_10_gram86_right_eq : splitChild? row27758Orientation.signs box27758_10_gram86_run0 0 0 1 9 (140292551077981) true = box27758_10_gram86_right := by decide +kernel

private def box27758_10_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram86_left.bind (run row27758Orientation.signs 30 0x85baa861a8212160a1656094b584657485938271a26182618741764153414031762121608230a1657594659461946094819386436543439195419031))).map Grid.toRows)
private def box27758_10_gram87_run0 : Option (Grid 12) := box27758_10_gram87_run0Rows.map Grid.ofRows
private theorem box27758_10_gram87_run0_eq : (box27758_10_gram86_left.bind (run row27758Orientation.signs 30 0x85baa861a8212160a1656094b584657485938271a26182618741764153414031762121608230a1657594659461946094819386436543439195419031)) = box27758_10_gram87_run0 := by decide +kernel

private theorem box27758_10_gram87_run : box27758_10_gram86_left.bind (run row27758Orientation.signs 30 0x85baa861a8212160a1656094b584657485938271a26182618741764153414031762121608230a1657594659461946094819386436543439195419031) = box27758_10_gram87_run0 :=
  box27758_10_gram87_run0_eq

def box27758_10_gram87 : Tree 12 := .close 30 0x85baa861a8212160a1656094b584657485938271a26182618741764153414031762121608230a1657594659461946094819386436543439195419031
private theorem box27758_10_gram87_checked : box27758_10_gram87.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram86_left = true :=
  Tree.checkToFrom_close_eq box27758_10_gram87_run (by decide +kernel)

private def box27758_10_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram86_right.bind (run row27758Orientation.signs 22 0x85bab584a861a84186418541a4504081a461a061a16565946194609484938193654380434391509195419031))).map Grid.toRows)
private def box27758_10_gram88_run0 : Option (Grid 12) := box27758_10_gram88_run0Rows.map Grid.ofRows
private theorem box27758_10_gram88_run0_eq : (box27758_10_gram86_right.bind (run row27758Orientation.signs 22 0x85bab584a861a84186418541a4504081a461a061a16565946194609484938193654380434391509195419031)) = box27758_10_gram88_run0 := by decide +kernel

private theorem box27758_10_gram88_run : box27758_10_gram86_right.bind (run row27758Orientation.signs 22 0x85bab584a861a84186418541a4504081a461a061a16565946194609484938193654380434391509195419031) = box27758_10_gram88_run0 :=
  box27758_10_gram88_run0_eq

def box27758_10_gram88 : Tree 12 := .close 22 0x85bab584a861a84186418541a4504081a461a061a16565946194609484938193654380434391509195419031
private theorem box27758_10_gram88_checked : box27758_10_gram88.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram86_right = true :=
  Tree.checkToFrom_close_eq box27758_10_gram88_run (by decide +kernel)

def box27758_10_gram86 : Tree 12 := .split 1 0x9764 1 9 (140292551077981) box27758_10_gram87 box27758_10_gram88
private theorem box27758_10_gram86_checked : box27758_10_gram86.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram82_right = true :=
  Tree.checkToFrom_split_eq box27758_10_gram86_run box27758_10_gram86_left_eq box27758_10_gram86_right_eq box27758_10_gram87_checked box27758_10_gram88_checked

def box27758_10_gram82 : Tree 12 := .split 14 0x76207062609443817081874153414031819380434391509195419031 4 6 (-107021585650406) box27758_10_gram83 box27758_10_gram86
private theorem box27758_10_gram82_checked : box27758_10_gram82.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram81_left = true :=
  Tree.checkToFrom_split_eq box27758_10_gram82_run box27758_10_gram82_left_eq box27758_10_gram82_right_eq box27758_10_gram83_checked box27758_10_gram86_checked

private def box27758_10_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram81_right.bind (run row27758Orientation.signs 32 0x915495b3b398b395b980b095b054b593b980b480b083b398b980b0834081b398b9848490b480408153418490b083b072438170814081874180318490819380434391509195419031))).map Grid.toRows)
private def box27758_10_gram89_run0 : Option (Grid 12) := box27758_10_gram89_run0Rows.map Grid.ofRows
private theorem box27758_10_gram89_run0_eq : (box27758_10_gram81_right.bind (run row27758Orientation.signs 32 0x915495b3b398b395b980b095b054b593b980b480b083b398b980b0834081b398b9848490b480408153418490b083b072438170814081874180318490819380434391509195419031)) = box27758_10_gram89_run0 := by decide +kernel

private def box27758_10_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram89_run0.bind (run row27758Orientation.signs 4 0x915495b3b398b395))).map Grid.toRows)
private def box27758_10_gram89_run32 : Option (Grid 12) := box27758_10_gram89_run32Rows.map Grid.ofRows
private theorem box27758_10_gram89_run32_eq : (box27758_10_gram89_run0.bind (run row27758Orientation.signs 4 0x915495b3b398b395)) = box27758_10_gram89_run32 := by decide +kernel

private theorem box27758_10_gram89_run : box27758_10_gram81_right.bind (run row27758Orientation.signs 36 0x915495b3b398b395b980b095b054b593b980b480b083b398b980b0834081b398b9848490b480408153418490b083b072438170814081874180318490819380434391509195419031) = box27758_10_gram89_run32 :=
  run_from_eq row27758Orientation.signs 32 4 0x915495b3b398b395b980b095b054b593b980b480b083b398b980b0834081b398b9848490b480408153418490b083b072438170814081874180318490819380434391509195419031 box27758_10_gram89_run0_eq (box27758_10_gram89_run32_eq)

def box27758_10_gram89 : Tree 12 := .close 36 0x915495b3b398b395b980b095b054b593b980b480b083b398b980b0834081b398b9848490b480408153418490b083b072438170814081874180318490819380434391509195419031
private theorem box27758_10_gram89_checked : box27758_10_gram89.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram81_right = true :=
  Tree.checkToFrom_close_eq box27758_10_gram89_run (by decide +kernel)

def box27758_10_gram81 : Tree 12 := .split 0 0x0 1 9 (149943854940380) box27758_10_gram82 box27758_10_gram89
private theorem box27758_10_gram81_checked : box27758_10_gram81.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram80_left = true :=
  Tree.checkToFrom_split_eq box27758_10_gram81_run box27758_10_gram81_left_eq box27758_10_gram81_right_eq box27758_10_gram82_checked box27758_10_gram89_checked

private theorem box27758_10_gram90_run : box27758_10_gram80_right.bind (run row27758Orientation.signs 0 0x0) = box27758_10_gram80_right :=
  run_from_zero row27758Orientation.signs 0 box27758_10_gram80_right

private def box27758_10_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram80_right 0 0 1 9 (149943854940380) false).map Grid.toRows)
private def box27758_10_gram90_left : Option (Grid 12) := box27758_10_gram90_leftRows.map Grid.ofRows
private theorem box27758_10_gram90_left_eq : splitChild? row27758Orientation.signs box27758_10_gram80_right 0 0 1 9 (149943854940380) false = box27758_10_gram90_left := by decide +kernel

private def box27758_10_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram80_right 0 0 1 9 (149943854940380) true).map Grid.toRows)
private def box27758_10_gram90_right : Option (Grid 12) := box27758_10_gram90_rightRows.map Grid.ofRows
private theorem box27758_10_gram90_right_eq : splitChild? row27758Orientation.signs box27758_10_gram80_right 0 0 1 9 (149943854940380) true = box27758_10_gram90_right := by decide +kernel

private def box27758_10_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram90_left.bind (run row27758Orientation.signs 8 0x82305341803140318193439197819031))).map Grid.toRows)
private def box27758_10_gram91_run0 : Option (Grid 12) := box27758_10_gram91_run0Rows.map Grid.ofRows
private theorem box27758_10_gram91_run0_eq : (box27758_10_gram90_left.bind (run row27758Orientation.signs 8 0x82305341803140318193439197819031)) = box27758_10_gram91_run0 := by decide +kernel

private theorem box27758_10_gram91_run : box27758_10_gram90_left.bind (run row27758Orientation.signs 8 0x82305341803140318193439197819031) = box27758_10_gram91_run0 :=
  box27758_10_gram91_run0_eq

private def box27758_10_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram91_run0 0 0 4 6 (-84614898436102) false).map Grid.toRows)
private def box27758_10_gram91_left : Option (Grid 12) := box27758_10_gram91_leftRows.map Grid.ofRows
private theorem box27758_10_gram91_left_eq : splitChild? row27758Orientation.signs box27758_10_gram91_run0 0 0 4 6 (-84614898436102) false = box27758_10_gram91_left := by decide +kernel

private def box27758_10_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram91_run0 0 0 4 6 (-84614898436102) true).map Grid.toRows)
private def box27758_10_gram91_right : Option (Grid 12) := box27758_10_gram91_rightRows.map Grid.ofRows
private theorem box27758_10_gram91_right_eq : splitChild? row27758Orientation.signs box27758_10_gram91_run0 0 0 4 6 (-84614898436102) true = box27758_10_gram91_right := by decide +kernel

private def box27758_10_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram91_left.bind (run row27758Orientation.signs 5 0x82618641216061946094))).map Grid.toRows)
private def box27758_10_gram92_run0 : Option (Grid 12) := box27758_10_gram92_run0Rows.map Grid.ofRows
private theorem box27758_10_gram92_run0_eq : (box27758_10_gram91_left.bind (run row27758Orientation.signs 5 0x82618641216061946094)) = box27758_10_gram92_run0 := by decide +kernel

private theorem box27758_10_gram92_run : box27758_10_gram91_left.bind (run row27758Orientation.signs 5 0x82618641216061946094) = box27758_10_gram92_run0 :=
  box27758_10_gram92_run0_eq

private def box27758_10_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram92_run0 0 0 1 9 (140292551077981) false).map Grid.toRows)
private def box27758_10_gram92_left : Option (Grid 12) := box27758_10_gram92_leftRows.map Grid.ofRows
private theorem box27758_10_gram92_left_eq : splitChild? row27758Orientation.signs box27758_10_gram92_run0 0 0 1 9 (140292551077981) false = box27758_10_gram92_left := by decide +kernel

private def box27758_10_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram92_run0 0 0 1 9 (140292551077981) true).map Grid.toRows)
private def box27758_10_gram92_right : Option (Grid 12) := box27758_10_gram92_rightRows.map Grid.ofRows
private theorem box27758_10_gram92_right_eq : splitChild? row27758Orientation.signs box27758_10_gram92_run0 0 0 1 9 (140292551077981) true = box27758_10_gram92_right := by decide +kernel

private def box27758_10_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram92_left.bind (run row27758Orientation.signs 29 0x85baa841a450a1656574a461a06176212160a1656094b58475848593654153414031762065946194709460947054759184914391509195419031))).map Grid.toRows)
private def box27758_10_gram93_run0 : Option (Grid 12) := box27758_10_gram93_run0Rows.map Grid.ofRows
private theorem box27758_10_gram93_run0_eq : (box27758_10_gram92_left.bind (run row27758Orientation.signs 29 0x85baa841a450a1656574a461a06176212160a1656094b58475848593654153414031762065946194709460947054759184914391509195419031)) = box27758_10_gram93_run0 := by decide +kernel

private theorem box27758_10_gram93_run : box27758_10_gram92_left.bind (run row27758Orientation.signs 29 0x85baa841a450a1656574a461a06176212160a1656094b58475848593654153414031762065946194709460947054759184914391509195419031) = box27758_10_gram93_run0 :=
  box27758_10_gram93_run0_eq

def box27758_10_gram93 : Tree 12 := .close 29 0x85baa841a450a1656574a461a06176212160a1656094b58475848593654153414031762065946194709460947054759184914391509195419031
private theorem box27758_10_gram93_checked : box27758_10_gram93.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram92_left = true :=
  Tree.checkToFrom_close_eq box27758_10_gram93_run (by decide +kernel)

private def box27758_10_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram92_right.bind (run row27758Orientation.signs 32 0x605465a360a2a382a06282a1a381a28140818271a361a2618261a061a841a34184902180a450a3103210a186a895a165a182a0628271a461a2618261a0618741864185416541534180312180a165659463946194609481936543804384914391509195419031))).map Grid.toRows)
private def box27758_10_gram94_run0 : Option (Grid 12) := box27758_10_gram94_run0Rows.map Grid.ofRows
private theorem box27758_10_gram94_run0_eq : (box27758_10_gram92_right.bind (run row27758Orientation.signs 32 0x605465a360a2a382a06282a1a381a28140818271a361a2618261a061a841a34184902180a450a3103210a186a895a165a182a0628271a461a2618261a0618741864185416541534180312180a165659463946194609481936543804384914391509195419031)) = box27758_10_gram94_run0 := by decide +kernel

private def box27758_10_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram94_run0.bind (run row27758Orientation.signs 19 0x605465a360a2a382a06282a1a381a28140818271a361a2618261a061a841a34184902180a450))).map Grid.toRows)
private def box27758_10_gram94_run32 : Option (Grid 12) := box27758_10_gram94_run32Rows.map Grid.ofRows
private theorem box27758_10_gram94_run32_eq : (box27758_10_gram94_run0.bind (run row27758Orientation.signs 19 0x605465a360a2a382a06282a1a381a28140818271a361a2618261a061a841a34184902180a450)) = box27758_10_gram94_run32 := by decide +kernel

private theorem box27758_10_gram94_run : box27758_10_gram92_right.bind (run row27758Orientation.signs 51 0x605465a360a2a382a06282a1a381a28140818271a361a2618261a061a841a34184902180a450a3103210a186a895a165a182a0628271a461a2618261a0618741864185416541534180312180a165659463946194609481936543804384914391509195419031) = box27758_10_gram94_run32 :=
  run_from_eq row27758Orientation.signs 32 19 0x605465a360a2a382a06282a1a381a28140818271a361a2618261a061a841a34184902180a450a3103210a186a895a165a182a0628271a461a2618261a0618741864185416541534180312180a165659463946194609481936543804384914391509195419031 box27758_10_gram94_run0_eq (box27758_10_gram94_run32_eq)

def box27758_10_gram94 : Tree 12 := .close 51 0x605465a360a2a382a06282a1a381a28140818271a361a2618261a061a841a34184902180a450a3103210a186a895a165a182a0628271a461a2618261a0618741864185416541534180312180a165659463946194609481936543804384914391509195419031
private theorem box27758_10_gram94_checked : box27758_10_gram94.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram92_right = true :=
  Tree.checkToFrom_close_eq box27758_10_gram94_run (by decide +kernel)

def box27758_10_gram92 : Tree 12 := .split 5 0x82618641216061946094 1 9 (140292551077981) box27758_10_gram93 box27758_10_gram94
private theorem box27758_10_gram92_checked : box27758_10_gram92.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram91_left = true :=
  Tree.checkToFrom_split_eq box27758_10_gram92_run box27758_10_gram92_left_eq box27758_10_gram92_right_eq box27758_10_gram93_checked box27758_10_gram94_checked

private theorem box27758_10_gram95_run : box27758_10_gram91_right.bind (run row27758Orientation.signs 0 0x0) = box27758_10_gram91_right :=
  run_from_zero row27758Orientation.signs 0 box27758_10_gram91_right

private def box27758_10_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram91_right 0 0 1 9 (140292551077981) false).map Grid.toRows)
private def box27758_10_gram95_left : Option (Grid 12) := box27758_10_gram95_leftRows.map Grid.ofRows
private theorem box27758_10_gram95_left_eq : splitChild? row27758Orientation.signs box27758_10_gram91_right 0 0 1 9 (140292551077981) false = box27758_10_gram95_left := by decide +kernel

private def box27758_10_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram91_right 0 0 1 9 (140292551077981) true).map Grid.toRows)
private def box27758_10_gram95_right : Option (Grid 12) := box27758_10_gram95_rightRows.map Grid.ofRows
private theorem box27758_10_gram95_right_eq : splitChild? row27758Orientation.signs box27758_10_gram91_right 0 0 1 9 (140292551077981) true = box27758_10_gram95_right := by decide +kernel

private def box27758_10_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram95_left.bind (run row27758Orientation.signs 20 0x85baa841a450a165b5848593a062a461a06165415341a16565946194609465438491439150919541))).map Grid.toRows)
private def box27758_10_gram96_run0 : Option (Grid 12) := box27758_10_gram96_run0Rows.map Grid.ofRows
private theorem box27758_10_gram96_run0_eq : (box27758_10_gram95_left.bind (run row27758Orientation.signs 20 0x85baa841a450a165b5848593a062a461a06165415341a16565946194609465438491439150919541)) = box27758_10_gram96_run0 := by decide +kernel

private theorem box27758_10_gram96_run : box27758_10_gram95_left.bind (run row27758Orientation.signs 20 0x85baa841a450a165b5848593a062a461a06165415341a16565946194609465438491439150919541) = box27758_10_gram96_run0 :=
  box27758_10_gram96_run0_eq

def box27758_10_gram96 : Tree 12 := .close 20 0x85baa841a450a165b5848593a062a461a06165415341a16565946194609465438491439150919541
private theorem box27758_10_gram96_checked : box27758_10_gram96.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram95_left = true :=
  Tree.checkToFrom_close_eq box27758_10_gram96_run (by decide +kernel)

private def box27758_10_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram95_right.bind (run row27758Orientation.signs 16 0x85a685936593a841864165415341a495a1656594619484938193654343919541))).map Grid.toRows)
private def box27758_10_gram97_run0 : Option (Grid 12) := box27758_10_gram97_run0Rows.map Grid.ofRows
private theorem box27758_10_gram97_run0_eq : (box27758_10_gram95_right.bind (run row27758Orientation.signs 16 0x85a685936593a841864165415341a495a1656594619484938193654343919541)) = box27758_10_gram97_run0 := by decide +kernel

private theorem box27758_10_gram97_run : box27758_10_gram95_right.bind (run row27758Orientation.signs 16 0x85a685936593a841864165415341a495a1656594619484938193654343919541) = box27758_10_gram97_run0 :=
  box27758_10_gram97_run0_eq

def box27758_10_gram97 : Tree 12 := .close 16 0x85a685936593a841864165415341a495a1656594619484938193654343919541
private theorem box27758_10_gram97_checked : box27758_10_gram97.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram95_right = true :=
  Tree.checkToFrom_close_eq box27758_10_gram97_run (by decide +kernel)

def box27758_10_gram95 : Tree 12 := .split 0 0x0 1 9 (140292551077981) box27758_10_gram96 box27758_10_gram97
private theorem box27758_10_gram95_checked : box27758_10_gram95.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram91_right = true :=
  Tree.checkToFrom_split_eq box27758_10_gram95_run box27758_10_gram95_left_eq box27758_10_gram95_right_eq box27758_10_gram96_checked box27758_10_gram97_checked

def box27758_10_gram91 : Tree 12 := .split 8 0x82305341803140318193439197819031 4 6 (-84614898436102) box27758_10_gram92 box27758_10_gram95
private theorem box27758_10_gram91_checked : box27758_10_gram91.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram90_left = true :=
  Tree.checkToFrom_split_eq box27758_10_gram91_run box27758_10_gram91_left_eq box27758_10_gram91_right_eq box27758_10_gram92_checked box27758_10_gram95_checked

private def box27758_10_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram90_right.bind (run row27758Orientation.signs 32 0x85bab5848541a8218490b4802180b08340818271a26182612180b398a165b9846184659382618490b4802160864082306094618460846543b072708140818741864153418031619484938193439180919031))).map Grid.toRows)
private def box27758_10_gram98_run0 : Option (Grid 12) := box27758_10_gram98_run0Rows.map Grid.ofRows
private theorem box27758_10_gram98_run0_eq : (box27758_10_gram90_right.bind (run row27758Orientation.signs 32 0x85bab5848541a8218490b4802180b08340818271a26182612180b398a165b9846184659382618490b4802160864082306094618460846543b072708140818741864153418031619484938193439180919031)) = box27758_10_gram98_run0 := by decide +kernel

private def box27758_10_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram98_run0.bind (run row27758Orientation.signs 9 0x85bab5848541a8218490b4802180b0834081))).map Grid.toRows)
private def box27758_10_gram98_run32 : Option (Grid 12) := box27758_10_gram98_run32Rows.map Grid.ofRows
private theorem box27758_10_gram98_run32_eq : (box27758_10_gram98_run0.bind (run row27758Orientation.signs 9 0x85bab5848541a8218490b4802180b0834081)) = box27758_10_gram98_run32 := by decide +kernel

private theorem box27758_10_gram98_run : box27758_10_gram90_right.bind (run row27758Orientation.signs 41 0x85bab5848541a8218490b4802180b08340818271a26182612180b398a165b9846184659382618490b4802160864082306094618460846543b072708140818741864153418031619484938193439180919031) = box27758_10_gram98_run32 :=
  run_from_eq row27758Orientation.signs 32 9 0x85bab5848541a8218490b4802180b08340818271a26182612180b398a165b9846184659382618490b4802160864082306094618460846543b072708140818741864153418031619484938193439180919031 box27758_10_gram98_run0_eq (box27758_10_gram98_run32_eq)

def box27758_10_gram98 : Tree 12 := .close 41 0x85bab5848541a8218490b4802180b08340818271a26182612180b398a165b9846184659382618490b4802160864082306094618460846543b072708140818741864153418031619484938193439180919031
private theorem box27758_10_gram98_checked : box27758_10_gram98.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram90_right = true :=
  Tree.checkToFrom_close_eq box27758_10_gram98_run (by decide +kernel)

def box27758_10_gram90 : Tree 12 := .split 0 0x0 1 9 (149943854940380) box27758_10_gram91 box27758_10_gram98
private theorem box27758_10_gram90_checked : box27758_10_gram90.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram80_right = true :=
  Tree.checkToFrom_split_eq box27758_10_gram90_run box27758_10_gram90_left_eq box27758_10_gram90_right_eq box27758_10_gram91_checked box27758_10_gram98_checked

def box27758_10_gram80 : Tree 12 := .split 2 0x43818193 4 6 (-95818242043254) box27758_10_gram81 box27758_10_gram90
private theorem box27758_10_gram80_checked : box27758_10_gram80.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram79_left = true :=
  Tree.checkToFrom_split_eq box27758_10_gram80_run box27758_10_gram80_left_eq box27758_10_gram80_right_eq box27758_10_gram81_checked box27758_10_gram90_checked

private def box27758_10_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram79_right.bind (run row27758Orientation.signs 12 0x408184908230408180318490619481938093804343919031))).map Grid.toRows)
private def box27758_10_gram99_run0 : Option (Grid 12) := box27758_10_gram99_run0Rows.map Grid.ofRows
private theorem box27758_10_gram99_run0_eq : (box27758_10_gram79_right.bind (run row27758Orientation.signs 12 0x408184908230408180318490619481938093804343919031)) = box27758_10_gram99_run0 := by decide +kernel

private theorem box27758_10_gram99_run : box27758_10_gram79_right.bind (run row27758Orientation.signs 12 0x408184908230408180318490619481938093804343919031) = box27758_10_gram99_run0 :=
  box27758_10_gram99_run0_eq

private def box27758_10_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram99_run0 0 0 4 6 (-95818242043254) false).map Grid.toRows)
private def box27758_10_gram99_left : Option (Grid 12) := box27758_10_gram99_leftRows.map Grid.ofRows
private theorem box27758_10_gram99_left_eq : splitChild? row27758Orientation.signs box27758_10_gram99_run0 0 0 4 6 (-95818242043254) false = box27758_10_gram99_left := by decide +kernel

private def box27758_10_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram99_run0 0 0 4 6 (-95818242043254) true).map Grid.toRows)
private def box27758_10_gram99_right : Option (Grid 12) := box27758_10_gram99_rightRows.map Grid.ofRows
private theorem box27758_10_gram99_right_eq : splitChild? row27758Orientation.signs box27758_10_gram99_run0 0 0 4 6 (-95818242043254) true = box27758_10_gram99_right := by decide +kernel

private theorem box27758_10_gram100_run : box27758_10_gram99_left.bind (run row27758Orientation.signs 0 0x0) = box27758_10_gram99_left :=
  run_from_zero row27758Orientation.signs 0 box27758_10_gram99_left

private def box27758_10_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram99_left 0 0 1 9 (188549070389976) false).map Grid.toRows)
private def box27758_10_gram100_left : Option (Grid 12) := box27758_10_gram100_leftRows.map Grid.ofRows
private theorem box27758_10_gram100_left_eq : splitChild? row27758Orientation.signs box27758_10_gram99_left 0 0 1 9 (188549070389976) false = box27758_10_gram100_left := by decide +kernel

private def box27758_10_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram99_left 0 0 1 9 (188549070389976) true).map Grid.toRows)
private def box27758_10_gram100_right : Option (Grid 12) := box27758_10_gram100_rightRows.map Grid.ofRows
private theorem box27758_10_gram100_right_eq : splitChild? row27758Orientation.signs box27758_10_gram99_left 0 0 1 9 (188549070389976) true = box27758_10_gram100_right := by decide +kernel

private def box27758_10_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram100_left.bind (run row27758Orientation.signs 23 0xb3982160b984854153418490b480b083438140818490b3986094b984b07270814081874180316184819395419031))).map Grid.toRows)
private def box27758_10_gram101_run0 : Option (Grid 12) := box27758_10_gram101_run0Rows.map Grid.ofRows
private theorem box27758_10_gram101_run0_eq : (box27758_10_gram100_left.bind (run row27758Orientation.signs 23 0xb3982160b984854153418490b480b083438140818490b3986094b984b07270814081874180316184819395419031)) = box27758_10_gram101_run0 := by decide +kernel

private theorem box27758_10_gram101_run : box27758_10_gram100_left.bind (run row27758Orientation.signs 23 0xb3982160b984854153418490b480b083438140818490b3986094b984b07270814081874180316184819395419031) = box27758_10_gram101_run0 :=
  box27758_10_gram101_run0_eq

private def box27758_10_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram101_run0 0 0 4 6 (-107021585650406) false).map Grid.toRows)
private def box27758_10_gram101_left : Option (Grid 12) := box27758_10_gram101_leftRows.map Grid.ofRows
private theorem box27758_10_gram101_left_eq : splitChild? row27758Orientation.signs box27758_10_gram101_run0 0 0 4 6 (-107021585650406) false = box27758_10_gram101_left := by decide +kernel

private def box27758_10_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram101_run0 0 0 4 6 (-107021585650406) true).map Grid.toRows)
private def box27758_10_gram101_right : Option (Grid 12) := box27758_10_gram101_rightRows.map Grid.ofRows
private theorem box27758_10_gram101_right_eq : splitChild? row27758Orientation.signs box27758_10_gram101_run0 0 0 4 6 (-107021585650406) true = box27758_10_gram101_right := by decide +kernel

private def box27758_10_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram101_left.bind (run row27758Orientation.signs 15 0x85bab593a8212180b398a26182618641b9802160a165659461946094b083))).map Grid.toRows)
private def box27758_10_gram102_run0 : Option (Grid 12) := box27758_10_gram102_run0Rows.map Grid.ofRows
private theorem box27758_10_gram102_run0_eq : (box27758_10_gram101_left.bind (run row27758Orientation.signs 15 0x85bab593a8212180b398a26182618641b9802160a165659461946094b083)) = box27758_10_gram102_run0 := by decide +kernel

private theorem box27758_10_gram102_run : box27758_10_gram101_left.bind (run row27758Orientation.signs 15 0x85bab593a8212180b398a26182618641b9802160a165659461946094b083) = box27758_10_gram102_run0 :=
  box27758_10_gram102_run0_eq

def box27758_10_gram102 : Tree 12 := .close 15 0x85bab593a8212180b398a26182618641b9802160a165659461946094b083
private theorem box27758_10_gram102_checked : box27758_10_gram102.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram101_left = true :=
  Tree.checkToFrom_close_eq box27758_10_gram102_run (by decide +kernel)

private def box27758_10_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram101_right.bind (run row27758Orientation.signs 32 0xb182b17282a1b281a26182612180b140b287b1a5a16565748764b593a182a2618261864165417621b9802180a1656594619461848264b0834281826142608640))).map Grid.toRows)
private def box27758_10_gram103_run0 : Option (Grid 12) := box27758_10_gram103_run0Rows.map Grid.ofRows
private theorem box27758_10_gram103_run0_eq : (box27758_10_gram101_right.bind (run row27758Orientation.signs 32 0xb182b17282a1b281a26182612180b140b287b1a5a16565748764b593a182a2618261864165417621b9802180a1656594619461848264b0834281826142608640)) = box27758_10_gram103_run0 := by decide +kernel

private theorem box27758_10_gram103_run : box27758_10_gram101_right.bind (run row27758Orientation.signs 32 0xb182b17282a1b281a26182612180b140b287b1a5a16565748764b593a182a2618261864165417621b9802180a1656594619461848264b0834281826142608640) = box27758_10_gram103_run0 :=
  box27758_10_gram103_run0_eq

def box27758_10_gram103 : Tree 12 := .close 32 0xb182b17282a1b281a26182612180b140b287b1a5a16565748764b593a182a2618261864165417621b9802180a1656594619461848264b0834281826142608640
private theorem box27758_10_gram103_checked : box27758_10_gram103.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram101_right = true :=
  Tree.checkToFrom_close_eq box27758_10_gram103_run (by decide +kernel)

def box27758_10_gram101 : Tree 12 := .split 23 0xb3982160b984854153418490b480b083438140818490b3986094b984b07270814081874180316184819395419031 4 6 (-107021585650406) box27758_10_gram102 box27758_10_gram103
private theorem box27758_10_gram101_checked : box27758_10_gram101.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram100_left = true :=
  Tree.checkToFrom_split_eq box27758_10_gram101_run box27758_10_gram101_left_eq box27758_10_gram101_right_eq box27758_10_gram102_checked box27758_10_gram103_checked

private def box27758_10_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram100_right.bind (run row27758Orientation.signs 32 0x85bab593a861b980b398a165b98461846593b083b082826153418231a821b480218086403210b3986394b984b083b0824381a26182618490b48021808640b398a1656094b984618460844081826186418541803184902160659461946094618460848193809395419031))).map Grid.toRows)
private def box27758_10_gram104_run0 : Option (Grid 12) := box27758_10_gram104_run0Rows.map Grid.ofRows
private theorem box27758_10_gram104_run0_eq : (box27758_10_gram100_right.bind (run row27758Orientation.signs 32 0x85bab593a861b980b398a165b98461846593b083b082826153418231a821b480218086403210b3986394b984b083b0824381a26182618490b48021808640b398a1656094b984618460844081826186418541803184902160659461946094618460848193809395419031)) = box27758_10_gram104_run0 := by decide +kernel

private def box27758_10_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram104_run0.bind (run row27758Orientation.signs 21 0x85bab593a861b980b398a165b98461846593b083b082826153418231a821b480218086403210b3986394))).map Grid.toRows)
private def box27758_10_gram104_run32 : Option (Grid 12) := box27758_10_gram104_run32Rows.map Grid.ofRows
private theorem box27758_10_gram104_run32_eq : (box27758_10_gram104_run0.bind (run row27758Orientation.signs 21 0x85bab593a861b980b398a165b98461846593b083b082826153418231a821b480218086403210b3986394)) = box27758_10_gram104_run32 := by decide +kernel

private theorem box27758_10_gram104_run : box27758_10_gram100_right.bind (run row27758Orientation.signs 53 0x85bab593a861b980b398a165b98461846593b083b082826153418231a821b480218086403210b3986394b984b083b0824381a26182618490b48021808640b398a1656094b984618460844081826186418541803184902160659461946094618460848193809395419031) = box27758_10_gram104_run32 :=
  run_from_eq row27758Orientation.signs 32 21 0x85bab593a861b980b398a165b98461846593b083b082826153418231a821b480218086403210b3986394b984b083b0824381a26182618490b48021808640b398a1656094b984618460844081826186418541803184902160659461946094618460848193809395419031 box27758_10_gram104_run0_eq (box27758_10_gram104_run32_eq)

def box27758_10_gram104 : Tree 12 := .close 53 0x85bab593a861b980b398a165b98461846593b083b082826153418231a821b480218086403210b3986394b984b083b0824381a26182618490b48021808640b398a1656094b984618460844081826186418541803184902160659461946094618460848193809395419031
private theorem box27758_10_gram104_checked : box27758_10_gram104.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram100_right = true :=
  Tree.checkToFrom_close_eq box27758_10_gram104_run (by decide +kernel)

def box27758_10_gram100 : Tree 12 := .split 0 0x0 1 9 (188549070389976) box27758_10_gram101 box27758_10_gram104
private theorem box27758_10_gram100_checked : box27758_10_gram100.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram99_left = true :=
  Tree.checkToFrom_split_eq box27758_10_gram100_run box27758_10_gram100_left_eq box27758_10_gram100_right_eq box27758_10_gram101_checked box27758_10_gram104_checked

private def box27758_10_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram99_right.bind (run row27758Orientation.signs 27 0x82615341a82121804396a261826165412180a16563946184826182969264428143618261654142602160864043966194609461846084))).map Grid.toRows)
private def box27758_10_gram105_run0 : Option (Grid 12) := box27758_10_gram105_run0Rows.map Grid.ofRows
private theorem box27758_10_gram105_run0_eq : (box27758_10_gram99_right.bind (run row27758Orientation.signs 27 0x82615341a82121804396a261826165412180a16563946184826182969264428143618261654142602160864043966194609461846084)) = box27758_10_gram105_run0 := by decide +kernel

private theorem box27758_10_gram105_run : box27758_10_gram99_right.bind (run row27758Orientation.signs 27 0x82615341a82121804396a261826165412180a16563946184826182969264428143618261654142602160864043966194609461846084) = box27758_10_gram105_run0 :=
  box27758_10_gram105_run0_eq

private def box27758_10_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram105_run0 0 0 1 9 (188549070389976) false).map Grid.toRows)
private def box27758_10_gram105_left : Option (Grid 12) := box27758_10_gram105_leftRows.map Grid.ofRows
private theorem box27758_10_gram105_left_eq : splitChild? row27758Orientation.signs box27758_10_gram105_run0 0 0 1 9 (188549070389976) false = box27758_10_gram105_left := by decide +kernel

private def box27758_10_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram105_run0 0 0 1 9 (188549070389976) true).map Grid.toRows)
private def box27758_10_gram105_right : Option (Grid 12) := box27758_10_gram105_rightRows.map Grid.ofRows
private theorem box27758_10_gram105_right_eq : splitChild? row27758Orientation.signs box27758_10_gram105_run0 0 0 1 9 (188549070389976) true = box27758_10_gram105_right := by decide +kernel

private def box27758_10_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram105_left.bind (run row27758Orientation.signs 18 0x61a5a182a281a2618261864165412180a186a16561846593819380938261954190312180))).map Grid.toRows)
private def box27758_10_gram106_run0 : Option (Grid 12) := box27758_10_gram106_run0Rows.map Grid.ofRows
private theorem box27758_10_gram106_run0_eq : (box27758_10_gram105_left.bind (run row27758Orientation.signs 18 0x61a5a182a281a2618261864165412180a186a16561846593819380938261954190312180)) = box27758_10_gram106_run0 := by decide +kernel

private theorem box27758_10_gram106_run : box27758_10_gram105_left.bind (run row27758Orientation.signs 18 0x61a5a182a281a2618261864165412180a186a16561846593819380938261954190312180) = box27758_10_gram106_run0 :=
  box27758_10_gram106_run0_eq

def box27758_10_gram106 : Tree 12 := .close 18 0x61a5a182a281a2618261864165412180a186a16561846593819380938261954190312180
private theorem box27758_10_gram106_checked : box27758_10_gram106.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram105_left = true :=
  Tree.checkToFrom_close_eq box27758_10_gram106_run (by decide +kernel)

private def box27758_10_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram105_right.bind (run row27758Orientation.signs 9 0x5431539885a6859365936543869143919541))).map Grid.toRows)
private def box27758_10_gram107_run0 : Option (Grid 12) := box27758_10_gram107_run0Rows.map Grid.ofRows
private theorem box27758_10_gram107_run0_eq : (box27758_10_gram105_right.bind (run row27758Orientation.signs 9 0x5431539885a6859365936543869143919541)) = box27758_10_gram107_run0 := by decide +kernel

private theorem box27758_10_gram107_run : box27758_10_gram105_right.bind (run row27758Orientation.signs 9 0x5431539885a6859365936543869143919541) = box27758_10_gram107_run0 :=
  box27758_10_gram107_run0_eq

def box27758_10_gram107 : Tree 12 := .close 9 0x5431539885a6859365936543869143919541
private theorem box27758_10_gram107_checked : box27758_10_gram107.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram105_right = true :=
  Tree.checkToFrom_close_eq box27758_10_gram107_run (by decide +kernel)

def box27758_10_gram105 : Tree 12 := .split 27 0x82615341a82121804396a261826165412180a16563946184826182969264428143618261654142602160864043966194609461846084 1 9 (188549070389976) box27758_10_gram106 box27758_10_gram107
private theorem box27758_10_gram105_checked : box27758_10_gram105.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram99_right = true :=
  Tree.checkToFrom_split_eq box27758_10_gram105_run box27758_10_gram105_left_eq box27758_10_gram105_right_eq box27758_10_gram106_checked box27758_10_gram107_checked

def box27758_10_gram99 : Tree 12 := .split 12 0x408184908230408180318490619481938093804343919031 4 6 (-95818242043254) box27758_10_gram100 box27758_10_gram105
private theorem box27758_10_gram99_checked : box27758_10_gram99.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram79_right = true :=
  Tree.checkToFrom_split_eq box27758_10_gram99_run box27758_10_gram99_left_eq box27758_10_gram99_right_eq box27758_10_gram100_checked box27758_10_gram105_checked

def box27758_10_gram79 : Tree 12 := .split 0 0x0 1 9 (169246462665178) box27758_10_gram80 box27758_10_gram99
private theorem box27758_10_gram79_checked : box27758_10_gram79.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram78_left = true :=
  Tree.checkToFrom_split_eq box27758_10_gram79_run box27758_10_gram79_left_eq box27758_10_gram79_right_eq box27758_10_gram80_checked box27758_10_gram99_checked

private def box27758_10_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram78_right.bind (run row27758Orientation.signs 1 0x4396))).map Grid.toRows)
private def box27758_10_gram108_run0 : Option (Grid 12) := box27758_10_gram108_run0Rows.map Grid.ofRows
private theorem box27758_10_gram108_run0_eq : (box27758_10_gram78_right.bind (run row27758Orientation.signs 1 0x4396)) = box27758_10_gram108_run0 := by decide +kernel

private theorem box27758_10_gram108_run : box27758_10_gram78_right.bind (run row27758Orientation.signs 1 0x4396) = box27758_10_gram108_run0 :=
  box27758_10_gram108_run0_eq

private def box27758_10_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram108_run0 0 0 1 9 (169246462665178) false).map Grid.toRows)
private def box27758_10_gram108_left : Option (Grid 12) := box27758_10_gram108_leftRows.map Grid.ofRows
private theorem box27758_10_gram108_left_eq : splitChild? row27758Orientation.signs box27758_10_gram108_run0 0 0 1 9 (169246462665178) false = box27758_10_gram108_left := by decide +kernel

private def box27758_10_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram108_run0 0 0 1 9 (169246462665178) true).map Grid.toRows)
private def box27758_10_gram108_right : Option (Grid 12) := box27758_10_gram108_rightRows.map Grid.ofRows
private theorem box27758_10_gram108_right_eq : splitChild? row27758Orientation.signs box27758_10_gram108_run0 0 0 1 9 (169246462665178) true = box27758_10_gram108_right := by decide +kernel

private def box27758_10_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram108_left.bind (run row27758Orientation.signs 1 0x4391))).map Grid.toRows)
private def box27758_10_gram109_run0 : Option (Grid 12) := box27758_10_gram109_run0Rows.map Grid.ofRows
private theorem box27758_10_gram109_run0_eq : (box27758_10_gram108_left.bind (run row27758Orientation.signs 1 0x4391)) = box27758_10_gram109_run0 := by decide +kernel

private theorem box27758_10_gram109_run : box27758_10_gram108_left.bind (run row27758Orientation.signs 1 0x4391) = box27758_10_gram109_run0 :=
  box27758_10_gram109_run0_eq

private def box27758_10_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram109_run0 0 0 4 6 (-51004867614646) false).map Grid.toRows)
private def box27758_10_gram109_left : Option (Grid 12) := box27758_10_gram109_leftRows.map Grid.ofRows
private theorem box27758_10_gram109_left_eq : splitChild? row27758Orientation.signs box27758_10_gram109_run0 0 0 4 6 (-51004867614646) false = box27758_10_gram109_left := by decide +kernel

private def box27758_10_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram109_run0 0 0 4 6 (-51004867614646) true).map Grid.toRows)
private def box27758_10_gram109_right : Option (Grid 12) := box27758_10_gram109_rightRows.map Grid.ofRows
private theorem box27758_10_gram109_right_eq : splitChild? row27758Orientation.signs box27758_10_gram109_run0 0 0 4 6 (-51004867614646) true = box27758_10_gram109_right := by decide +kernel

private def box27758_10_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram109_left.bind (run row27758Orientation.signs 2 0x53416194))).map Grid.toRows)
private def box27758_10_gram110_run0 : Option (Grid 12) := box27758_10_gram110_run0Rows.map Grid.ofRows
private theorem box27758_10_gram110_run0_eq : (box27758_10_gram109_left.bind (run row27758Orientation.signs 2 0x53416194)) = box27758_10_gram110_run0 := by decide +kernel

private theorem box27758_10_gram110_run : box27758_10_gram109_left.bind (run row27758Orientation.signs 2 0x53416194) = box27758_10_gram110_run0 :=
  box27758_10_gram110_run0_eq

private def box27758_10_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram110_run0 0 0 1 9 (149943854940380) false).map Grid.toRows)
private def box27758_10_gram110_left : Option (Grid 12) := box27758_10_gram110_leftRows.map Grid.ofRows
private theorem box27758_10_gram110_left_eq : splitChild? row27758Orientation.signs box27758_10_gram110_run0 0 0 1 9 (149943854940380) false = box27758_10_gram110_left := by decide +kernel

private def box27758_10_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram110_run0 0 0 1 9 (149943854940380) true).map Grid.toRows)
private def box27758_10_gram110_right : Option (Grid 12) := box27758_10_gram110_rightRows.map Grid.ofRows
private theorem box27758_10_gram110_right_eq : splitChild? row27758Orientation.signs box27758_10_gram110_run0 0 0 1 9 (149943854940380) true = box27758_10_gram110_right := by decide +kernel

private def box27758_10_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram110_left.bind (run row27758Orientation.signs 17 0x6593654153414396869463946184849386414396a495639461948493819343919541))).map Grid.toRows)
private def box27758_10_gram111_run0 : Option (Grid 12) := box27758_10_gram111_run0Rows.map Grid.ofRows
private theorem box27758_10_gram111_run0_eq : (box27758_10_gram110_left.bind (run row27758Orientation.signs 17 0x6593654153414396869463946184849386414396a495639461948493819343919541)) = box27758_10_gram111_run0 := by decide +kernel

private theorem box27758_10_gram111_run : box27758_10_gram110_left.bind (run row27758Orientation.signs 17 0x6593654153414396869463946184849386414396a495639461948493819343919541) = box27758_10_gram111_run0 :=
  box27758_10_gram111_run0_eq

private def box27758_10_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram111_run0 0 0 4 6 (-62208211221798) false).map Grid.toRows)
private def box27758_10_gram111_left : Option (Grid 12) := box27758_10_gram111_leftRows.map Grid.ofRows
private theorem box27758_10_gram111_left_eq : splitChild? row27758Orientation.signs box27758_10_gram111_run0 0 0 4 6 (-62208211221798) false = box27758_10_gram111_left := by decide +kernel

private def box27758_10_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram111_run0 0 0 4 6 (-62208211221798) true).map Grid.toRows)
private def box27758_10_gram111_right : Option (Grid 12) := box27758_10_gram111_rightRows.map Grid.ofRows
private theorem box27758_10_gram111_right_eq : splitChild? row27758Orientation.signs box27758_10_gram111_run0 0 0 4 6 (-62208211221798) true = box27758_10_gram111_right := by decide +kernel

private def box27758_10_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram111_left.bind (run row27758Orientation.signs 18 0x85a686a58593a861a841a165618465938493a4618641654153414396a165639461946184))).map Grid.toRows)
private def box27758_10_gram112_run0 : Option (Grid 12) := box27758_10_gram112_run0Rows.map Grid.ofRows
private theorem box27758_10_gram112_run0_eq : (box27758_10_gram111_left.bind (run row27758Orientation.signs 18 0x85a686a58593a861a841a165618465938493a4618641654153414396a165639461946184)) = box27758_10_gram112_run0 := by decide +kernel

private theorem box27758_10_gram112_run : box27758_10_gram111_left.bind (run row27758Orientation.signs 18 0x85a686a58593a861a841a165618465938493a4618641654153414396a165639461946184) = box27758_10_gram112_run0 :=
  box27758_10_gram112_run0_eq

def box27758_10_gram112 : Tree 12 := .close 18 0x85a686a58593a861a841a165618465938493a4618641654153414396a165639461946184
private theorem box27758_10_gram112_checked : box27758_10_gram112.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram111_left = true :=
  Tree.checkToFrom_close_eq box27758_10_gram112_run (by decide +kernel)

private def box27758_10_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram111_right.bind (run row27758Orientation.signs 13 0x86a585936593a861a8418641654153414396a165639461946541))).map Grid.toRows)
private def box27758_10_gram113_run0 : Option (Grid 12) := box27758_10_gram113_run0Rows.map Grid.ofRows
private theorem box27758_10_gram113_run0_eq : (box27758_10_gram111_right.bind (run row27758Orientation.signs 13 0x86a585936593a861a8418641654153414396a165639461946541)) = box27758_10_gram113_run0 := by decide +kernel

private theorem box27758_10_gram113_run : box27758_10_gram111_right.bind (run row27758Orientation.signs 13 0x86a585936593a861a8418641654153414396a165639461946541) = box27758_10_gram113_run0 :=
  box27758_10_gram113_run0_eq

def box27758_10_gram113 : Tree 12 := .close 13 0x86a585936593a861a8418641654153414396a165639461946541
private theorem box27758_10_gram113_checked : box27758_10_gram113.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram111_right = true :=
  Tree.checkToFrom_close_eq box27758_10_gram113_run (by decide +kernel)

def box27758_10_gram111 : Tree 12 := .split 17 0x6593654153414396869463946184849386414396a495639461948493819343919541 4 6 (-62208211221798) box27758_10_gram112 box27758_10_gram113
private theorem box27758_10_gram111_checked : box27758_10_gram111.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram110_left = true :=
  Tree.checkToFrom_split_eq box27758_10_gram111_run box27758_10_gram111_left_eq box27758_10_gram111_right_eq box27758_10_gram112_checked box27758_10_gram113_checked

private def box27758_10_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram110_right.bind (run row27758Orientation.signs 18 0x86a585936593a861a841864165415341a495a16561946184659384938193654343919541))).map Grid.toRows)
private def box27758_10_gram114_run0 : Option (Grid 12) := box27758_10_gram114_run0Rows.map Grid.ofRows
private theorem box27758_10_gram114_run0_eq : (box27758_10_gram110_right.bind (run row27758Orientation.signs 18 0x86a585936593a861a841864165415341a495a16561946184659384938193654343919541)) = box27758_10_gram114_run0 := by decide +kernel

private theorem box27758_10_gram114_run : box27758_10_gram110_right.bind (run row27758Orientation.signs 18 0x86a585936593a861a841864165415341a495a16561946184659384938193654343919541) = box27758_10_gram114_run0 :=
  box27758_10_gram114_run0_eq

def box27758_10_gram114 : Tree 12 := .close 18 0x86a585936593a861a841864165415341a495a16561946184659384938193654343919541
private theorem box27758_10_gram114_checked : box27758_10_gram114.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram110_right = true :=
  Tree.checkToFrom_close_eq box27758_10_gram114_run (by decide +kernel)

def box27758_10_gram110 : Tree 12 := .split 2 0x53416194 1 9 (149943854940380) box27758_10_gram111 box27758_10_gram114
private theorem box27758_10_gram110_checked : box27758_10_gram110.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram109_left = true :=
  Tree.checkToFrom_split_eq box27758_10_gram110_run box27758_10_gram110_left_eq box27758_10_gram110_right_eq box27758_10_gram111_checked box27758_10_gram114_checked

private def box27758_10_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram109_right.bind (run row27758Orientation.signs 2 0x94314396))).map Grid.toRows)
private def box27758_10_gram115_run0 : Option (Grid 12) := box27758_10_gram115_run0Rows.map Grid.ofRows
private theorem box27758_10_gram115_run0_eq : (box27758_10_gram109_right.bind (run row27758Orientation.signs 2 0x94314396)) = box27758_10_gram115_run0 := by decide +kernel

private theorem box27758_10_gram115_run : box27758_10_gram109_right.bind (run row27758Orientation.signs 2 0x94314396) = box27758_10_gram115_run0 :=
  box27758_10_gram115_run0_eq

def box27758_10_gram115 : Tree 12 := .close 2 0x94314396
private theorem box27758_10_gram115_checked : box27758_10_gram115.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram109_right = true :=
  Tree.checkToFrom_close_eq box27758_10_gram115_run (by decide +kernel)

def box27758_10_gram109 : Tree 12 := .split 1 0x4391 4 6 (-51004867614646) box27758_10_gram110 box27758_10_gram115
private theorem box27758_10_gram109_checked : box27758_10_gram109.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram108_left = true :=
  Tree.checkToFrom_split_eq box27758_10_gram109_run box27758_10_gram109_left_eq box27758_10_gram109_right_eq box27758_10_gram110_checked box27758_10_gram115_checked

private def box27758_10_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram108_right.bind (run row27758Orientation.signs 3 0x419391434391))).map Grid.toRows)
private def box27758_10_gram116_run0 : Option (Grid 12) := box27758_10_gram116_run0Rows.map Grid.ofRows
private theorem box27758_10_gram116_run0_eq : (box27758_10_gram108_right.bind (run row27758Orientation.signs 3 0x419391434391)) = box27758_10_gram116_run0 := by decide +kernel

private theorem box27758_10_gram116_run : box27758_10_gram108_right.bind (run row27758Orientation.signs 3 0x419391434391) = box27758_10_gram116_run0 :=
  box27758_10_gram116_run0_eq

def box27758_10_gram116 : Tree 12 := .close 3 0x419391434391
private theorem box27758_10_gram116_checked : box27758_10_gram116.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram108_right = true :=
  Tree.checkToFrom_close_eq box27758_10_gram116_run (by decide +kernel)

def box27758_10_gram108 : Tree 12 := .split 1 0x4396 1 9 (169246462665178) box27758_10_gram109 box27758_10_gram116
private theorem box27758_10_gram108_checked : box27758_10_gram108.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram78_right = true :=
  Tree.checkToFrom_split_eq box27758_10_gram108_run box27758_10_gram108_left_eq box27758_10_gram108_right_eq box27758_10_gram109_checked box27758_10_gram116_checked

def box27758_10_gram78 : Tree 12 := .split 0 0x0 4 6 (-73411554828950) box27758_10_gram79 box27758_10_gram108
theorem box27758_10_gram78_checked : box27758_10_gram78.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box27758_10_gram78_run box27758_10_gram78_left_eq box27758_10_gram78_right_eq box27758_10_gram79_checked box27758_10_gram108_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
