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
private def box27686_27_gram1416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1406_right.bind (run row27686Orientation.signs 4 0x978387a1817387a1))).map Grid.toRows)
private def box27686_27_gram1416_run0 : Option (Grid 12) := box27686_27_gram1416_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1416_run0_eq : (box27686_27_gram1406_right.bind (run row27686Orientation.signs 4 0x978387a1817387a1)) = box27686_27_gram1416_run0 := by decide +kernel

private theorem box27686_27_gram1416_run : box27686_27_gram1406_right.bind (run row27686Orientation.signs 4 0x978387a1817387a1) = box27686_27_gram1416_run0 :=
  box27686_27_gram1416_run0_eq

private def box27686_27_gram1416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1416_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram1416_left : Option (Grid 12) := box27686_27_gram1416_leftRows.map Grid.ofRows
private theorem box27686_27_gram1416_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1416_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram1416_left := by decide +kernel

private def box27686_27_gram1416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1416_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram1416_right : Option (Grid 12) := box27686_27_gram1416_rightRows.map Grid.ofRows
private theorem box27686_27_gram1416_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1416_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram1416_right := by decide +kernel

private def box27686_27_gram1417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1416_left.bind (run row27686Orientation.signs 32 0x90b88073b07287a1b781b281708182719841874190318490b297b197917481939783918382738173807387a1b7814081847197418731903192a0b180b098b0849174b793b193819397839183817387a1a08184909840b398917481939783a273817321738073984387a184a14371403184a084903270b0a843a79174a9838173a073807387a1a471a37143717031))).map Grid.toRows)
private def box27686_27_gram1417_run0 : Option (Grid 12) := box27686_27_gram1417_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1417_run0_eq : (box27686_27_gram1416_left.bind (run row27686Orientation.signs 32 0x90b88073b07287a1b781b281708182719841874190318490b297b197917481939783918382738173807387a1b7814081847197418731903192a0b180b098b0849174b793b193819397839183817387a1a08184909840b398917481939783a273817321738073984387a184a14371403184a084903270b0a843a79174a9838173a073807387a1a471a37143717031)) = box27686_27_gram1417_run0 := by decide +kernel

private def box27686_27_gram1417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1417_run0.bind (run row27686Orientation.signs 32 0x90b88073b07287a1b781b281708182719841874190318490b297b197917481939783918382738173807387a1b7814081847197418731903192a0b180b098b0849174b793b1938193978391838173))).map Grid.toRows)
private def box27686_27_gram1417_run32 : Option (Grid 12) := box27686_27_gram1417_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1417_run32_eq : (box27686_27_gram1417_run0.bind (run row27686Orientation.signs 32 0x90b88073b07287a1b781b281708182719841874190318490b297b197917481939783918382738173807387a1b7814081847197418731903192a0b180b098b0849174b793b1938193978391838173)) = box27686_27_gram1417_run32 := by decide +kernel

private def box27686_27_gram1417_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1417_run32.bind (run row27686Orientation.signs 7 0x90b88073b07287a1b781b2817081))).map Grid.toRows)
private def box27686_27_gram1417_run64 : Option (Grid 12) := box27686_27_gram1417_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1417_run64_eq : (box27686_27_gram1417_run32.bind (run row27686Orientation.signs 7 0x90b88073b07287a1b781b2817081)) = box27686_27_gram1417_run64 := by decide +kernel

private theorem box27686_27_gram1417_run : box27686_27_gram1416_left.bind (run row27686Orientation.signs 71 0x90b88073b07287a1b781b281708182719841874190318490b297b197917481939783918382738173807387a1b7814081847197418731903192a0b180b098b0849174b793b193819397839183817387a1a08184909840b398917481939783a273817321738073984387a184a14371403184a084903270b0a843a79174a9838173a073807387a1a471a37143717031) = box27686_27_gram1417_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x90b88073b07287a1b781b281708182719841874190318490b297b197917481939783918382738173807387a1b7814081847197418731903192a0b180b098b0849174b793b193819397839183817387a1a08184909840b398917481939783a273817321738073984387a184a14371403184a084903270b0a843a79174a9838173a073807387a1a471a37143717031 box27686_27_gram1417_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x90b88073b07287a1b781b281708182719841874190318490b297b197917481939783918382738173807387a1b7814081847197418731903192a0b180b098b0849174b793b1938193978391838173 box27686_27_gram1417_run32_eq (box27686_27_gram1417_run64_eq))

def box27686_27_gram1417 : Tree 12 := .close 71 0x90b88073b07287a1b781b281708182719841874190318490b297b197917481939783918382738173807387a1b7814081847197418731903192a0b180b098b0849174b793b193819397839183817387a1a08184909840b398917481939783a273817321738073984387a184a14371403184a084903270b0a843a79174a9838173a073807387a1a471a37143717031
private theorem box27686_27_gram1417_checked : box27686_27_gram1417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1416_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1417_run (by decide +kernel)

private def box27686_27_gram1418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1416_right.bind (run row27686Orientation.signs 4 0x7653637275a17031))).map Grid.toRows)
private def box27686_27_gram1418_run0 : Option (Grid 12) := box27686_27_gram1418_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1418_run0_eq : (box27686_27_gram1416_right.bind (run row27686Orientation.signs 4 0x7653637275a17031)) = box27686_27_gram1418_run0 := by decide +kernel

private theorem box27686_27_gram1418_run : box27686_27_gram1416_right.bind (run row27686Orientation.signs 4 0x7653637275a17031) = box27686_27_gram1418_run0 :=
  box27686_27_gram1418_run0_eq

private def box27686_27_gram1418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1418_run0 0 0 3 7 (97080175932041) false).map Grid.toRows)
private def box27686_27_gram1418_left : Option (Grid 12) := box27686_27_gram1418_leftRows.map Grid.ofRows
private theorem box27686_27_gram1418_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1418_run0 0 0 3 7 (97080175932041) false = box27686_27_gram1418_left := by decide +kernel

private def box27686_27_gram1418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1418_run0 0 0 3 7 (97080175932041) true).map Grid.toRows)
private def box27686_27_gram1418_right : Option (Grid 12) := box27686_27_gram1418_rightRows.map Grid.ofRows
private theorem box27686_27_gram1418_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1418_run0 0 0 3 7 (97080175932041) true = box27686_27_gram1418_right := by decide +kernel

private def box27686_27_gram1419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1418_left.bind (run row27686Orientation.signs 6 0x327076536372607270313270))).map Grid.toRows)
private def box27686_27_gram1419_run0 : Option (Grid 12) := box27686_27_gram1419_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1419_run0_eq : (box27686_27_gram1418_left.bind (run row27686Orientation.signs 6 0x327076536372607270313270)) = box27686_27_gram1419_run0 := by decide +kernel

private theorem box27686_27_gram1419_run : box27686_27_gram1418_left.bind (run row27686Orientation.signs 6 0x327076536372607270313270) = box27686_27_gram1419_run0 :=
  box27686_27_gram1419_run0_eq

private def box27686_27_gram1419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1419_run0 0 0 1 10 (67764750603253) false).map Grid.toRows)
private def box27686_27_gram1419_left : Option (Grid 12) := box27686_27_gram1419_leftRows.map Grid.ofRows
private theorem box27686_27_gram1419_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1419_run0 0 0 1 10 (67764750603253) false = box27686_27_gram1419_left := by decide +kernel

private def box27686_27_gram1419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1419_run0 0 0 1 10 (67764750603253) true).map Grid.toRows)
private def box27686_27_gram1419_right : Option (Grid 12) := box27686_27_gram1419_rightRows.map Grid.ofRows
private theorem box27686_27_gram1419_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1419_run0 0 0 1 10 (67764750603253) true = box27686_27_gram1419_right := by decide +kernel

private def box27686_27_gram1420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1419_left.bind (run row27686Orientation.signs 14 0x817387a1637091838173763287a16371983061758173807387a175a1))).map Grid.toRows)
private def box27686_27_gram1420_run0 : Option (Grid 12) := box27686_27_gram1420_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1420_run0_eq : (box27686_27_gram1419_left.bind (run row27686Orientation.signs 14 0x817387a1637091838173763287a16371983061758173807387a175a1)) = box27686_27_gram1420_run0 := by decide +kernel

private theorem box27686_27_gram1420_run : box27686_27_gram1419_left.bind (run row27686Orientation.signs 14 0x817387a1637091838173763287a16371983061758173807387a175a1) = box27686_27_gram1420_run0 :=
  box27686_27_gram1420_run0_eq

private def box27686_27_gram1420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1420_run0 0 0 1 7 (-33823315091178) false).map Grid.toRows)
private def box27686_27_gram1420_left : Option (Grid 12) := box27686_27_gram1420_leftRows.map Grid.ofRows
private theorem box27686_27_gram1420_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1420_run0 0 0 1 7 (-33823315091178) false = box27686_27_gram1420_left := by decide +kernel

private def box27686_27_gram1420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1420_run0 0 0 1 7 (-33823315091178) true).map Grid.toRows)
private def box27686_27_gram1420_right : Option (Grid 12) := box27686_27_gram1420_rightRows.map Grid.ofRows
private theorem box27686_27_gram1420_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1420_run0 0 0 1 7 (-33823315091178) true = box27686_27_gram1420_right := by decide +kernel

private def box27686_27_gram1421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1420_left.bind (run row27686Orientation.signs 32 0x409898b69675849397838673807397539843763287a184716371537143719541903140316370327096b843a761759174978391838673817360736072763287a175a184a154a1a4715471a3716371983170318490))).map Grid.toRows)
private def box27686_27_gram1421_run0 : Option (Grid 12) := box27686_27_gram1421_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1421_run0_eq : (box27686_27_gram1420_left.bind (run row27686Orientation.signs 32 0x409898b69675849397838673807397539843763287a184716371537143719541903140316370327096b843a761759174978391838673817360736072763287a175a184a154a1a4715471a3716371983170318490)) = box27686_27_gram1421_run0 := by decide +kernel

private def box27686_27_gram1421_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1421_run0.bind (run row27686Orientation.signs 10 0x409898b696758493978386738073975398437632))).map Grid.toRows)
private def box27686_27_gram1421_run32 : Option (Grid 12) := box27686_27_gram1421_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1421_run32_eq : (box27686_27_gram1421_run0.bind (run row27686Orientation.signs 10 0x409898b696758493978386738073975398437632)) = box27686_27_gram1421_run32 := by decide +kernel

private theorem box27686_27_gram1421_run : box27686_27_gram1420_left.bind (run row27686Orientation.signs 42 0x409898b69675849397838673807397539843763287a184716371537143719541903140316370327096b843a761759174978391838673817360736072763287a175a184a154a1a4715471a3716371983170318490) = box27686_27_gram1421_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x409898b69675849397838673807397539843763287a184716371537143719541903140316370327096b843a761759174978391838673817360736072763287a175a184a154a1a4715471a3716371983170318490 box27686_27_gram1421_run0_eq (box27686_27_gram1421_run32_eq)

def box27686_27_gram1421 : Tree 12 := .close 42 0x409898b69675849397838673807397539843763287a184716371537143719541903140316370327096b843a761759174978391838673817360736072763287a175a184a154a1a4715471a3716371983170318490
private theorem box27686_27_gram1421_checked : box27686_27_gram1421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1420_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1421_run (by decide +kernel)

private def box27686_27_gram1422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1420_right.bind (run row27686Orientation.signs 32 0x40988497908798b69675978386736352763287a184a14051954198318490637096b863a860875286a6859183867385738273527381735073a6536352763287a185a185715471637153716370327052738173607287a175a1a471a371537198317031))).map Grid.toRows)
private def box27686_27_gram1422_run0 : Option (Grid 12) := box27686_27_gram1422_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1422_run0_eq : (box27686_27_gram1420_right.bind (run row27686Orientation.signs 32 0x40988497908798b69675978386736352763287a184a14051954198318490637096b863a860875286a6859183867385738273527381735073a6536352763287a185a185715471637153716370327052738173607287a175a1a471a371537198317031)) = box27686_27_gram1422_run0 := by decide +kernel

private def box27686_27_gram1422_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1422_run0.bind (run row27686Orientation.signs 17 0x40988497908798b69675978386736352763287a184a14051954198318490637096b8))).map Grid.toRows)
private def box27686_27_gram1422_run32 : Option (Grid 12) := box27686_27_gram1422_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1422_run32_eq : (box27686_27_gram1422_run0.bind (run row27686Orientation.signs 17 0x40988497908798b69675978386736352763287a184a14051954198318490637096b8)) = box27686_27_gram1422_run32 := by decide +kernel

private theorem box27686_27_gram1422_run : box27686_27_gram1420_right.bind (run row27686Orientation.signs 49 0x40988497908798b69675978386736352763287a184a14051954198318490637096b863a860875286a6859183867385738273527381735073a6536352763287a185a185715471637153716370327052738173607287a175a1a471a371537198317031) = box27686_27_gram1422_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x40988497908798b69675978386736352763287a184a14051954198318490637096b863a860875286a6859183867385738273527381735073a6536352763287a185a185715471637153716370327052738173607287a175a1a471a371537198317031 box27686_27_gram1422_run0_eq (box27686_27_gram1422_run32_eq)

def box27686_27_gram1422 : Tree 12 := .close 49 0x40988497908798b69675978386736352763287a184a14051954198318490637096b863a860875286a6859183867385738273527381735073a6536352763287a185a185715471637153716370327052738173607287a175a1a471a371537198317031
private theorem box27686_27_gram1422_checked : box27686_27_gram1422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1420_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1422_run (by decide +kernel)

def box27686_27_gram1420 : Tree 12 := .split 14 0x817387a1637091838173763287a16371983061758173807387a175a1 1 7 (-33823315091178) box27686_27_gram1421 box27686_27_gram1422
private theorem box27686_27_gram1420_checked : box27686_27_gram1420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1419_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1420_run box27686_27_gram1420_left_eq box27686_27_gram1420_right_eq box27686_27_gram1421_checked box27686_27_gram1422_checked

private def box27686_27_gram1423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1419_right.bind (run row27686Orientation.signs 18 0x8173807387a164a58173a653635287a16370527381735371617587a175a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram1423_run0 : Option (Grid 12) := box27686_27_gram1423_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1423_run0_eq : (box27686_27_gram1419_right.bind (run row27686Orientation.signs 18 0x8173807387a164a58173a653635287a16370527381735371617587a175a154a1a471a371)) = box27686_27_gram1423_run0 := by decide +kernel

private theorem box27686_27_gram1423_run : box27686_27_gram1419_right.bind (run row27686Orientation.signs 18 0x8173807387a164a58173a653635287a16370527381735371617587a175a154a1a471a371) = box27686_27_gram1423_run0 :=
  box27686_27_gram1423_run0_eq

private def box27686_27_gram1423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1423_run0 0 0 1 7 (-33823315091178) false).map Grid.toRows)
private def box27686_27_gram1423_left : Option (Grid 12) := box27686_27_gram1423_leftRows.map Grid.ofRows
private theorem box27686_27_gram1423_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1423_run0 0 0 1 7 (-33823315091178) false = box27686_27_gram1423_left := by decide +kernel

private def box27686_27_gram1423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1423_run0 0 0 1 7 (-33823315091178) true).map Grid.toRows)
private def box27686_27_gram1423_right : Option (Grid 12) := box27686_27_gram1423_rightRows.map Grid.ofRows
private theorem box27686_27_gram1423_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1423_run0 0 0 1 7 (-33823315091178) true = box27686_27_gram1423_right := by decide +kernel

private def box27686_27_gram1424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1423_left.bind (run row27686Orientation.signs 32 0x409898b6967584939783867397539843763287a184716371537143714051954190316370327096b843a7617560849174978391838673817380735073645360726352763287a175a184a154a1a4715471637153714371703184909830))).map Grid.toRows)
private def box27686_27_gram1424_run0 : Option (Grid 12) := box27686_27_gram1424_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1424_run0_eq : (box27686_27_gram1423_left.bind (run row27686Orientation.signs 32 0x409898b6967584939783867397539843763287a184716371537143714051954190316370327096b843a7617560849174978391838673817380735073645360726352763287a175a184a154a1a4715471637153714371703184909830)) = box27686_27_gram1424_run0 := by decide +kernel

private def box27686_27_gram1424_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1424_run0.bind (run row27686Orientation.signs 14 0x409898b6967584939783867397539843763287a18471637153714371))).map Grid.toRows)
private def box27686_27_gram1424_run32 : Option (Grid 12) := box27686_27_gram1424_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1424_run32_eq : (box27686_27_gram1424_run0.bind (run row27686Orientation.signs 14 0x409898b6967584939783867397539843763287a18471637153714371)) = box27686_27_gram1424_run32 := by decide +kernel

private theorem box27686_27_gram1424_run : box27686_27_gram1423_left.bind (run row27686Orientation.signs 46 0x409898b6967584939783867397539843763287a184716371537143714051954190316370327096b843a7617560849174978391838673817380735073645360726352763287a175a184a154a1a4715471637153714371703184909830) = box27686_27_gram1424_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x409898b6967584939783867397539843763287a184716371537143714051954190316370327096b843a7617560849174978391838673817380735073645360726352763287a175a184a154a1a4715471637153714371703184909830 box27686_27_gram1424_run0_eq (box27686_27_gram1424_run32_eq)

def box27686_27_gram1424 : Tree 12 := .close 46 0x409898b6967584939783867397539843763287a184716371537143714051954190316370327096b843a7617560849174978391838673817380735073645360726352763287a175a184a154a1a4715471637153714371703184909830
private theorem box27686_27_gram1424_checked : box27686_27_gram1424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1423_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1424_run (by decide +kernel)

private def box27686_27_gram1425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1423_right.bind (run row27686Orientation.signs 32 0x819798b69675978386736352763287a1954196b863a85286a68586738573827352738173a65391436352763287a185a1857154716371537163703270983043a761755273817380736072763287a175a1a3716371537143717031))).map Grid.toRows)
private def box27686_27_gram1425_run0 : Option (Grid 12) := box27686_27_gram1425_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1425_run0_eq : (box27686_27_gram1423_right.bind (run row27686Orientation.signs 32 0x819798b69675978386736352763287a1954196b863a85286a68586738573827352738173a65391436352763287a185a1857154716371537163703270983043a761755273817380736072763287a175a1a3716371537143717031)) = box27686_27_gram1425_run0 := by decide +kernel

private def box27686_27_gram1425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1425_run0.bind (run row27686Orientation.signs 13 0x819798b69675978386736352763287a1954196b863a85286a685))).map Grid.toRows)
private def box27686_27_gram1425_run32 : Option (Grid 12) := box27686_27_gram1425_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1425_run32_eq : (box27686_27_gram1425_run0.bind (run row27686Orientation.signs 13 0x819798b69675978386736352763287a1954196b863a85286a685)) = box27686_27_gram1425_run32 := by decide +kernel

private theorem box27686_27_gram1425_run : box27686_27_gram1423_right.bind (run row27686Orientation.signs 45 0x819798b69675978386736352763287a1954196b863a85286a68586738573827352738173a65391436352763287a185a1857154716371537163703270983043a761755273817380736072763287a175a1a3716371537143717031) = box27686_27_gram1425_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x819798b69675978386736352763287a1954196b863a85286a68586738573827352738173a65391436352763287a185a1857154716371537163703270983043a761755273817380736072763287a175a1a3716371537143717031 box27686_27_gram1425_run0_eq (box27686_27_gram1425_run32_eq)

def box27686_27_gram1425 : Tree 12 := .close 45 0x819798b69675978386736352763287a1954196b863a85286a68586738573827352738173a65391436352763287a185a1857154716371537163703270983043a761755273817380736072763287a175a1a3716371537143717031
private theorem box27686_27_gram1425_checked : box27686_27_gram1425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1423_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1425_run (by decide +kernel)

def box27686_27_gram1423 : Tree 12 := .split 18 0x8173807387a164a58173a653635287a16370527381735371617587a175a154a1a471a371 1 7 (-33823315091178) box27686_27_gram1424 box27686_27_gram1425
private theorem box27686_27_gram1423_checked : box27686_27_gram1423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1419_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1423_run box27686_27_gram1423_left_eq box27686_27_gram1423_right_eq box27686_27_gram1424_checked box27686_27_gram1425_checked

def box27686_27_gram1419 : Tree 12 := .split 6 0x327076536372607270313270 1 10 (67764750603253) box27686_27_gram1420 box27686_27_gram1423
private theorem box27686_27_gram1419_checked : box27686_27_gram1419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1418_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1419_run box27686_27_gram1419_left_eq box27686_27_gram1419_right_eq box27686_27_gram1420_checked box27686_27_gram1423_checked

private def box27686_27_gram1426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1418_right.bind (run row27686Orientation.signs 8 0x21733270765363726072537170313270))).map Grid.toRows)
private def box27686_27_gram1426_run0 : Option (Grid 12) := box27686_27_gram1426_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1426_run0_eq : (box27686_27_gram1418_right.bind (run row27686Orientation.signs 8 0x21733270765363726072537170313270)) = box27686_27_gram1426_run0 := by decide +kernel

private theorem box27686_27_gram1426_run : box27686_27_gram1418_right.bind (run row27686Orientation.signs 8 0x21733270765363726072537170313270) = box27686_27_gram1426_run0 :=
  box27686_27_gram1426_run0_eq

private def box27686_27_gram1426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1426_run0 0 0 1 10 (67764750603253) false).map Grid.toRows)
private def box27686_27_gram1426_left : Option (Grid 12) := box27686_27_gram1426_leftRows.map Grid.ofRows
private theorem box27686_27_gram1426_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1426_run0 0 0 1 10 (67764750603253) false = box27686_27_gram1426_left := by decide +kernel

private def box27686_27_gram1426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1426_run0 0 0 1 10 (67764750603253) true).map Grid.toRows)
private def box27686_27_gram1426_right : Option (Grid 12) := box27686_27_gram1426_rightRows.map Grid.ofRows
private theorem box27686_27_gram1426_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1426_run0 0 0 1 10 (67764750603253) true = box27686_27_gram1426_right := by decide +kernel

private def box27686_27_gram1427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1426_left.bind (run row27686Orientation.signs 19 0x8490637064a580736073a65376329831637091838173763287a16371617575a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram1427_run0 : Option (Grid 12) := box27686_27_gram1427_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1427_run0_eq : (box27686_27_gram1426_left.bind (run row27686Orientation.signs 19 0x8490637064a580736073a65376329831637091838173763287a16371617575a154a1a471a371)) = box27686_27_gram1427_run0 := by decide +kernel

private theorem box27686_27_gram1427_run : box27686_27_gram1426_left.bind (run row27686Orientation.signs 19 0x8490637064a580736073a65376329831637091838173763287a16371617575a154a1a471a371) = box27686_27_gram1427_run0 :=
  box27686_27_gram1427_run0_eq

private def box27686_27_gram1427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1427_run0 0 0 1 7 (-33823315091178) false).map Grid.toRows)
private def box27686_27_gram1427_left : Option (Grid 12) := box27686_27_gram1427_leftRows.map Grid.ofRows
private theorem box27686_27_gram1427_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1427_run0 0 0 1 7 (-33823315091178) false = box27686_27_gram1427_left := by decide +kernel

private def box27686_27_gram1427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1427_run0 0 0 1 7 (-33823315091178) true).map Grid.toRows)
private def box27686_27_gram1427_right : Option (Grid 12) := box27686_27_gram1427_rightRows.map Grid.ofRows
private theorem box27686_27_gram1427_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1427_run0 0 0 1 7 (-33823315091178) true = box27686_27_gram1427_right := by decide +kernel

private def box27686_27_gram1428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1427_left.bind (run row27686Orientation.signs 32 0x98b6867396539843763287a1847163715371437195416370327096b843a76175608491749783918386738173807364536072763287a175a184a1a47154716371537143717031))).map Grid.toRows)
private def box27686_27_gram1428_run0 : Option (Grid 12) := box27686_27_gram1428_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1428_run0_eq : (box27686_27_gram1427_left.bind (run row27686Orientation.signs 32 0x98b6867396539843763287a1847163715371437195416370327096b843a76175608491749783918386738173807364536072763287a175a184a1a47154716371537143717031)) = box27686_27_gram1428_run0 := by decide +kernel

private def box27686_27_gram1428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1428_run0.bind (run row27686Orientation.signs 3 0x98b686739653))).map Grid.toRows)
private def box27686_27_gram1428_run32 : Option (Grid 12) := box27686_27_gram1428_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1428_run32_eq : (box27686_27_gram1428_run0.bind (run row27686Orientation.signs 3 0x98b686739653)) = box27686_27_gram1428_run32 := by decide +kernel

private theorem box27686_27_gram1428_run : box27686_27_gram1427_left.bind (run row27686Orientation.signs 35 0x98b6867396539843763287a1847163715371437195416370327096b843a76175608491749783918386738173807364536072763287a175a184a1a47154716371537143717031) = box27686_27_gram1428_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x98b6867396539843763287a1847163715371437195416370327096b843a76175608491749783918386738173807364536072763287a175a184a1a47154716371537143717031 box27686_27_gram1428_run0_eq (box27686_27_gram1428_run32_eq)

def box27686_27_gram1428 : Tree 12 := .close 35 0x98b6867396539843763287a1847163715371437195416370327096b843a76175608491749783918386738173807364536072763287a175a184a1a47154716371537143717031
private theorem box27686_27_gram1428_checked : box27686_27_gram1428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1427_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1428_run (by decide +kernel)

private def box27686_27_gram1429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1427_right.bind (run row27686Orientation.signs 32 0x40988497908798b6967597838673763287a19541637096b863a8a675918386738173a653763287a184a1547163716370327061758173807360736072763287a175a1a371637140717031))).map Grid.toRows)
private def box27686_27_gram1429_run0 : Option (Grid 12) := box27686_27_gram1429_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1429_run0_eq : (box27686_27_gram1427_right.bind (run row27686Orientation.signs 32 0x40988497908798b6967597838673763287a19541637096b863a8a675918386738173a653763287a184a1547163716370327061758173807360736072763287a175a1a371637140717031)) = box27686_27_gram1429_run0 := by decide +kernel

private def box27686_27_gram1429_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1429_run0.bind (run row27686Orientation.signs 5 0x40988497908798b69675))).map Grid.toRows)
private def box27686_27_gram1429_run32 : Option (Grid 12) := box27686_27_gram1429_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1429_run32_eq : (box27686_27_gram1429_run0.bind (run row27686Orientation.signs 5 0x40988497908798b69675)) = box27686_27_gram1429_run32 := by decide +kernel

private theorem box27686_27_gram1429_run : box27686_27_gram1427_right.bind (run row27686Orientation.signs 37 0x40988497908798b6967597838673763287a19541637096b863a8a675918386738173a653763287a184a1547163716370327061758173807360736072763287a175a1a371637140717031) = box27686_27_gram1429_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x40988497908798b6967597838673763287a19541637096b863a8a675918386738173a653763287a184a1547163716370327061758173807360736072763287a175a1a371637140717031 box27686_27_gram1429_run0_eq (box27686_27_gram1429_run32_eq)

def box27686_27_gram1429 : Tree 12 := .close 37 0x40988497908798b6967597838673763287a19541637096b863a8a675918386738173a653763287a184a1547163716370327061758173807360736072763287a175a1a371637140717031
private theorem box27686_27_gram1429_checked : box27686_27_gram1429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1427_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1429_run (by decide +kernel)

def box27686_27_gram1427 : Tree 12 := .split 19 0x8490637064a580736073a65376329831637091838173763287a16371617575a154a1a471a371 1 7 (-33823315091178) box27686_27_gram1428 box27686_27_gram1429
private theorem box27686_27_gram1427_checked : box27686_27_gram1427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1426_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1427_run box27686_27_gram1427_left_eq box27686_27_gram1427_right_eq box27686_27_gram1428_checked box27686_27_gram1429_checked

private def box27686_27_gram1430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1426_right.bind (run row27686Orientation.signs 15 0x8490637061a58173a653763263707632637198306175807387a175a1a371))).map Grid.toRows)
private def box27686_27_gram1430_run0 : Option (Grid 12) := box27686_27_gram1430_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1430_run0_eq : (box27686_27_gram1426_right.bind (run row27686Orientation.signs 15 0x8490637061a58173a653763263707632637198306175807387a175a1a371)) = box27686_27_gram1430_run0 := by decide +kernel

private theorem box27686_27_gram1430_run : box27686_27_gram1426_right.bind (run row27686Orientation.signs 15 0x8490637061a58173a653763263707632637198306175807387a175a1a371) = box27686_27_gram1430_run0 :=
  box27686_27_gram1430_run0_eq

private def box27686_27_gram1430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1430_run0 0 0 1 7 (-33823315091178) false).map Grid.toRows)
private def box27686_27_gram1430_left : Option (Grid 12) := box27686_27_gram1430_leftRows.map Grid.ofRows
private theorem box27686_27_gram1430_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1430_run0 0 0 1 7 (-33823315091178) false = box27686_27_gram1430_left := by decide +kernel

private def box27686_27_gram1430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1430_run0 0 0 1 7 (-33823315091178) true).map Grid.toRows)
private def box27686_27_gram1430_right : Option (Grid 12) := box27686_27_gram1430_rightRows.map Grid.ofRows
private theorem box27686_27_gram1430_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1430_run0 0 0 1 7 (-33823315091178) true = box27686_27_gram1430_right := by decide +kernel

private def box27686_27_gram1431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1430_left.bind (run row27686Orientation.signs 32 0x409898b6967584939783867380739753984387a18471637153714371954190314031762121a0637096b843a7617591749783918386738173a07360736072763287a175a184a1a4715471a3716371a2717031))).map Grid.toRows)
private def box27686_27_gram1431_run0 : Option (Grid 12) := box27686_27_gram1431_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1431_run0_eq : (box27686_27_gram1430_left.bind (run row27686Orientation.signs 32 0x409898b6967584939783867380739753984387a18471637153714371954190314031762121a0637096b843a7617591749783918386738173a07360736072763287a175a184a1a4715471a3716371a2717031)) = box27686_27_gram1431_run0 := by decide +kernel

private def box27686_27_gram1431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1431_run0.bind (run row27686Orientation.signs 9 0x409898b69675849397838673807397539843))).map Grid.toRows)
private def box27686_27_gram1431_run32 : Option (Grid 12) := box27686_27_gram1431_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1431_run32_eq : (box27686_27_gram1431_run0.bind (run row27686Orientation.signs 9 0x409898b69675849397838673807397539843)) = box27686_27_gram1431_run32 := by decide +kernel

private theorem box27686_27_gram1431_run : box27686_27_gram1430_left.bind (run row27686Orientation.signs 41 0x409898b6967584939783867380739753984387a18471637153714371954190314031762121a0637096b843a7617591749783918386738173a07360736072763287a175a184a1a4715471a3716371a2717031) = box27686_27_gram1431_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x409898b6967584939783867380739753984387a18471637153714371954190314031762121a0637096b843a7617591749783918386738173a07360736072763287a175a184a1a4715471a3716371a2717031 box27686_27_gram1431_run0_eq (box27686_27_gram1431_run32_eq)

def box27686_27_gram1431 : Tree 12 := .close 41 0x409898b6967584939783867380739753984387a18471637153714371954190314031762121a0637096b843a7617591749783918386738173a07360736072763287a175a184a1a4715471a3716371a2717031
private theorem box27686_27_gram1431_checked : box27686_27_gram1431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1430_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1431_run (by decide +kernel)

private def box27686_27_gram1432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1430_right.bind (run row27686Orientation.signs 32 0x4098908798b696759783807387a184a186714051954198315031762196b86175867381732173763287a154716371537163703270617581736073507391436072763287a175a1a47143717031))).map Grid.toRows)
private def box27686_27_gram1432_run0 : Option (Grid 12) := box27686_27_gram1432_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1432_run0_eq : (box27686_27_gram1430_right.bind (run row27686Orientation.signs 32 0x4098908798b696759783807387a184a186714051954198315031762196b86175867381732173763287a154716371537163703270617581736073507391436072763287a175a1a47143717031)) = box27686_27_gram1432_run0 := by decide +kernel

private def box27686_27_gram1432_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1432_run0.bind (run row27686Orientation.signs 6 0x4098908798b6967597838073))).map Grid.toRows)
private def box27686_27_gram1432_run32 : Option (Grid 12) := box27686_27_gram1432_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1432_run32_eq : (box27686_27_gram1432_run0.bind (run row27686Orientation.signs 6 0x4098908798b6967597838073)) = box27686_27_gram1432_run32 := by decide +kernel

private theorem box27686_27_gram1432_run : box27686_27_gram1430_right.bind (run row27686Orientation.signs 38 0x4098908798b696759783807387a184a186714051954198315031762196b86175867381732173763287a154716371537163703270617581736073507391436072763287a175a1a47143717031) = box27686_27_gram1432_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x4098908798b696759783807387a184a186714051954198315031762196b86175867381732173763287a154716371537163703270617581736073507391436072763287a175a1a47143717031 box27686_27_gram1432_run0_eq (box27686_27_gram1432_run32_eq)

def box27686_27_gram1432 : Tree 12 := .close 38 0x4098908798b696759783807387a184a186714051954198315031762196b86175867381732173763287a154716371537163703270617581736073507391436072763287a175a1a47143717031
private theorem box27686_27_gram1432_checked : box27686_27_gram1432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1430_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1432_run (by decide +kernel)

def box27686_27_gram1430 : Tree 12 := .split 15 0x8490637061a58173a653763263707632637198306175807387a175a1a371 1 7 (-33823315091178) box27686_27_gram1431 box27686_27_gram1432
private theorem box27686_27_gram1430_checked : box27686_27_gram1430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1426_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1430_run box27686_27_gram1430_left_eq box27686_27_gram1430_right_eq box27686_27_gram1431_checked box27686_27_gram1432_checked

def box27686_27_gram1426 : Tree 12 := .split 8 0x21733270765363726072537170313270 1 10 (67764750603253) box27686_27_gram1427 box27686_27_gram1430
private theorem box27686_27_gram1426_checked : box27686_27_gram1426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1418_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1426_run box27686_27_gram1426_left_eq box27686_27_gram1426_right_eq box27686_27_gram1427_checked box27686_27_gram1430_checked

def box27686_27_gram1418 : Tree 12 := .split 4 0x7653637275a17031 3 7 (97080175932041) box27686_27_gram1419 box27686_27_gram1426
private theorem box27686_27_gram1418_checked : box27686_27_gram1418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1416_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1418_run box27686_27_gram1418_left_eq box27686_27_gram1418_right_eq box27686_27_gram1419_checked box27686_27_gram1426_checked

def box27686_27_gram1416 : Tree 12 := .split 4 0x978387a1817387a1 1 7 (-39416545444152) box27686_27_gram1417 box27686_27_gram1418
theorem box27686_27_gram1416_checked : box27686_27_gram1416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1406_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1416_run box27686_27_gram1416_left_eq box27686_27_gram1416_right_eq box27686_27_gram1417_checked box27686_27_gram1418_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
