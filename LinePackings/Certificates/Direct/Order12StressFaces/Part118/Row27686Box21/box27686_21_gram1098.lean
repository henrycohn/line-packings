module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1097_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_21_gram1098_run0 : Option (Grid 12) := box27686_21_gram1098_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1098_run0_eq : (box27686_21_gram1097_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_21_gram1098_run0 := by decide +kernel

private theorem box27686_21_gram1098_run : box27686_21_gram1097_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_21_gram1098_run0 :=
  box27686_21_gram1098_run0_eq

private def box27686_21_gram1098_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1098_run0 0 0 1 7 (-36381919437511) false).map Grid.toRows)
private def box27686_21_gram1098_left : Option (Grid 12) := box27686_21_gram1098_leftRows.map Grid.ofRows
private theorem box27686_21_gram1098_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1098_run0 0 0 1 7 (-36381919437511) false = box27686_21_gram1098_left := by decide +kernel

private def box27686_21_gram1098_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1098_run0 0 0 1 7 (-36381919437511) true).map Grid.toRows)
private def box27686_21_gram1098_right : Option (Grid 12) := box27686_21_gram1098_rightRows.map Grid.ofRows
private theorem box27686_21_gram1098_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1098_run0 0 0 1 7 (-36381919437511) true = box27686_21_gram1098_right := by decide +kernel

private def box27686_21_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1098_left.bind (run row27686Orientation.signs 32 0xb198b19791748193978391838173807387a1b7814081847197318731903184909840b19891748193978391838173807387a1847187319031917481939783b1839183817387a187319840b398b1849174819397838173807387a14081847187318490984091748193b78397838173807387a1408184718731849098409174819397838173807387a1408184718731917481939783817387a184a18731849098409174819397838173807387a191749783817387a198408193917484939783a273403184a03270983084a743a781732173a07380739143a07287a1a471a37143717031))).map Grid.toRows)
private def box27686_21_gram1099_run0 : Option (Grid 12) := box27686_21_gram1099_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1099_run0_eq : (box27686_21_gram1098_left.bind (run row27686Orientation.signs 32 0xb198b19791748193978391838173807387a1b7814081847197318731903184909840b19891748193978391838173807387a1847187319031917481939783b1839183817387a187319840b398b1849174819397838173807387a14081847187318490984091748193b78397838173807387a1408184718731849098409174819397838173807387a1408184718731917481939783817387a184a18731849098409174819397838173807387a191749783817387a198408193917484939783a273403184a03270983084a743a781732173a07380739143a07287a1a471a37143717031)) = box27686_21_gram1099_run0 := by decide +kernel

private def box27686_21_gram1099_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1099_run0.bind (run row27686Orientation.signs 32 0xb198b19791748193978391838173807387a1b7814081847197318731903184909840b19891748193978391838173807387a1847187319031917481939783b1839183817387a187319840b398b1849174819397838173807387a14081847187318490984091748193b78397838173807387a1408184718731849098409174819397838173807387a1408184718731917481939783817387a184a18731849098409174))).map Grid.toRows)
private def box27686_21_gram1099_run32 : Option (Grid 12) := box27686_21_gram1099_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1099_run32_eq : (box27686_21_gram1099_run0.bind (run row27686Orientation.signs 32 0xb198b19791748193978391838173807387a1b7814081847197318731903184909840b19891748193978391838173807387a1847187319031917481939783b1839183817387a187319840b398b1849174819397838173807387a14081847187318490984091748193b78397838173807387a1408184718731849098409174819397838173807387a1408184718731917481939783817387a184a18731849098409174)) = box27686_21_gram1099_run32 := by decide +kernel

private def box27686_21_gram1099_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1099_run32.bind (run row27686Orientation.signs 32 0xb198b19791748193978391838173807387a1b7814081847197318731903184909840b19891748193978391838173807387a1847187319031917481939783b1839183817387a187319840b398b1849174819397838173807387a14081847187318490))).map Grid.toRows)
private def box27686_21_gram1099_run64 : Option (Grid 12) := box27686_21_gram1099_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1099_run64_eq : (box27686_21_gram1099_run32.bind (run row27686Orientation.signs 32 0xb198b19791748193978391838173807387a1b7814081847197318731903184909840b19891748193978391838173807387a1847187319031917481939783b1839183817387a187319840b398b1849174819397838173807387a14081847187318490)) = box27686_21_gram1099_run64 := by decide +kernel

private def box27686_21_gram1099_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1099_run64.bind (run row27686Orientation.signs 17 0xb198b19791748193978391838173807387a1b7814081847197318731903184909840))).map Grid.toRows)
private def box27686_21_gram1099_run96 : Option (Grid 12) := box27686_21_gram1099_run96Rows.map Grid.ofRows
private theorem box27686_21_gram1099_run96_eq : (box27686_21_gram1099_run64.bind (run row27686Orientation.signs 17 0xb198b19791748193978391838173807387a1b7814081847197318731903184909840)) = box27686_21_gram1099_run96 := by decide +kernel

private theorem box27686_21_gram1099_run : box27686_21_gram1098_left.bind (run row27686Orientation.signs 113 0xb198b19791748193978391838173807387a1b7814081847197318731903184909840b19891748193978391838173807387a1847187319031917481939783b1839183817387a187319840b398b1849174819397838173807387a14081847187318490984091748193b78397838173807387a1408184718731849098409174819397838173807387a1408184718731917481939783817387a184a18731849098409174819397838173807387a191749783817387a198408193917484939783a273403184a03270983084a743a781732173a07380739143a07287a1a471a37143717031) = box27686_21_gram1099_run96 :=
  run_from_eq row27686Orientation.signs 32 81 0xb198b19791748193978391838173807387a1b7814081847197318731903184909840b19891748193978391838173807387a1847187319031917481939783b1839183817387a187319840b398b1849174819397838173807387a14081847187318490984091748193b78397838173807387a1408184718731849098409174819397838173807387a1408184718731917481939783817387a184a18731849098409174819397838173807387a191749783817387a198408193917484939783a273403184a03270983084a743a781732173a07380739143a07287a1a471a37143717031 box27686_21_gram1099_run0_eq (run_from_eq row27686Orientation.signs 32 49 0xb198b19791748193978391838173807387a1b7814081847197318731903184909840b19891748193978391838173807387a1847187319031917481939783b1839183817387a187319840b398b1849174819397838173807387a14081847187318490984091748193b78397838173807387a1408184718731849098409174819397838173807387a1408184718731917481939783817387a184a18731849098409174 box27686_21_gram1099_run32_eq (run_from_eq row27686Orientation.signs 32 17 0xb198b19791748193978391838173807387a1b7814081847197318731903184909840b19891748193978391838173807387a1847187319031917481939783b1839183817387a187319840b398b1849174819397838173807387a14081847187318490 box27686_21_gram1099_run64_eq (box27686_21_gram1099_run96_eq)))

private def box27686_21_gram1099_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1099_run96 0 0 1 10 (82107188418114) false).map Grid.toRows)
private def box27686_21_gram1099_left : Option (Grid 12) := box27686_21_gram1099_leftRows.map Grid.ofRows
private theorem box27686_21_gram1099_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1099_run96 0 0 1 10 (82107188418114) false = box27686_21_gram1099_left := by decide +kernel

private def box27686_21_gram1099_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1099_run96 0 0 1 10 (82107188418114) true).map Grid.toRows)
private def box27686_21_gram1099_right : Option (Grid 12) := box27686_21_gram1099_rightRows.map Grid.ofRows
private theorem box27686_21_gram1099_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1099_run96 0 0 1 10 (82107188418114) true = box27686_21_gram1099_right := by decide +kernel

private def box27686_21_gram1100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1099_left.bind (run row27686Orientation.signs 21 0x80b990b88073b07287a1b2a1ba81b7817081983187319031b198b1979174819397839183817387a1b781))).map Grid.toRows)
private def box27686_21_gram1100_run0 : Option (Grid 12) := box27686_21_gram1100_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1100_run0_eq : (box27686_21_gram1099_left.bind (run row27686Orientation.signs 21 0x80b990b88073b07287a1b2a1ba81b7817081983187319031b198b1979174819397839183817387a1b781)) = box27686_21_gram1100_run0 := by decide +kernel

private theorem box27686_21_gram1100_run : box27686_21_gram1099_left.bind (run row27686Orientation.signs 21 0x80b990b88073b07287a1b2a1ba81b7817081983187319031b198b1979174819397839183817387a1b781) = box27686_21_gram1100_run0 :=
  box27686_21_gram1100_run0_eq

def box27686_21_gram1100 : Tree 12 := .close 21 0x80b990b88073b07287a1b2a1ba81b7817081983187319031b198b1979174819397839183817387a1b781
private theorem box27686_21_gram1100_checked : box27686_21_gram1100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1099_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1100_run (by decide +kernel)

private def box27686_21_gram1101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1099_right.bind (run row27686Orientation.signs 32 0x715252b6b265b562b281b198b597b297b19752b69174819397839183827352738173217387a182a1b7819571954153419731873132709840b198b597b297b19791748193978391838173807387a1b781708140819571847154715371954197318731903192a08490a9409840b198b19791748193a983978391838173807387a175a154a1b781a0814081a4718471a37197318731903184909840))).map Grid.toRows)
private def box27686_21_gram1101_run0 : Option (Grid 12) := box27686_21_gram1101_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1101_run0_eq : (box27686_21_gram1099_right.bind (run row27686Orientation.signs 32 0x715252b6b265b562b281b198b597b297b19752b69174819397839183827352738173217387a182a1b7819571954153419731873132709840b198b597b297b19791748193978391838173807387a1b781708140819571847154715371954197318731903192a08490a9409840b198b19791748193a983978391838173807387a175a154a1b781a0814081a4718471a37197318731903184909840)) = box27686_21_gram1101_run0 := by decide +kernel

private def box27686_21_gram1101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1101_run0.bind (run row27686Orientation.signs 32 0x715252b6b265b562b281b198b597b297b19752b69174819397839183827352738173217387a182a1b7819571954153419731873132709840b198b597b297b19791748193978391838173807387a1b78170814081957184715471))).map Grid.toRows)
private def box27686_21_gram1101_run32 : Option (Grid 12) := box27686_21_gram1101_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1101_run32_eq : (box27686_21_gram1101_run0.bind (run row27686Orientation.signs 32 0x715252b6b265b562b281b198b597b297b19752b69174819397839183827352738173217387a182a1b7819571954153419731873132709840b198b597b297b19791748193978391838173807387a1b78170814081957184715471)) = box27686_21_gram1101_run32 := by decide +kernel

private def box27686_21_gram1101_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1101_run32.bind (run row27686Orientation.signs 13 0x715252b6b265b562b281b198b597b297b19752b6917481939783))).map Grid.toRows)
private def box27686_21_gram1101_run64 : Option (Grid 12) := box27686_21_gram1101_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1101_run64_eq : (box27686_21_gram1101_run32.bind (run row27686Orientation.signs 13 0x715252b6b265b562b281b198b597b297b19752b6917481939783)) = box27686_21_gram1101_run64 := by decide +kernel

private theorem box27686_21_gram1101_run : box27686_21_gram1099_right.bind (run row27686Orientation.signs 77 0x715252b6b265b562b281b198b597b297b19752b69174819397839183827352738173217387a182a1b7819571954153419731873132709840b198b597b297b19791748193978391838173807387a1b781708140819571847154715371954197318731903192a08490a9409840b198b19791748193a983978391838173807387a175a154a1b781a0814081a4718471a37197318731903184909840) = box27686_21_gram1101_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x715252b6b265b562b281b198b597b297b19752b69174819397839183827352738173217387a182a1b7819571954153419731873132709840b198b597b297b19791748193978391838173807387a1b781708140819571847154715371954197318731903192a08490a9409840b198b19791748193a983978391838173807387a175a154a1b781a0814081a4718471a37197318731903184909840 box27686_21_gram1101_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x715252b6b265b562b281b198b597b297b19752b69174819397839183827352738173217387a182a1b7819571954153419731873132709840b198b597b297b19791748193978391838173807387a1b78170814081957184715471 box27686_21_gram1101_run32_eq (box27686_21_gram1101_run64_eq))

def box27686_21_gram1101 : Tree 12 := .close 77 0x715252b6b265b562b281b198b597b297b19752b69174819397839183827352738173217387a182a1b7819571954153419731873132709840b198b597b297b19791748193978391838173807387a1b781708140819571847154715371954197318731903192a08490a9409840b198b19791748193a983978391838173807387a175a154a1b781a0814081a4718471a37197318731903184909840
private theorem box27686_21_gram1101_checked : box27686_21_gram1101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1099_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1101_run (by decide +kernel)

def box27686_21_gram1099 : Tree 12 := .split 113 0xb198b19791748193978391838173807387a1b7814081847197318731903184909840b19891748193978391838173807387a1847187319031917481939783b1839183817387a187319840b398b1849174819397838173807387a14081847187318490984091748193b78397838173807387a1408184718731849098409174819397838173807387a1408184718731917481939783817387a184a18731849098409174819397838173807387a191749783817387a198408193917484939783a273403184a03270983084a743a781732173a07380739143a07287a1a471a37143717031 1 10 (82107188418114) box27686_21_gram1100 box27686_21_gram1101
private theorem box27686_21_gram1099_checked : box27686_21_gram1099.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1098_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1099_run box27686_21_gram1099_left_eq box27686_21_gram1099_right_eq box27686_21_gram1100_checked box27686_21_gram1101_checked

private def box27686_21_gram1102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1098_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_21_gram1102_run0 : Option (Grid 12) := box27686_21_gram1102_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1102_run0_eq : (box27686_21_gram1098_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_21_gram1102_run0 := by decide +kernel

private theorem box27686_21_gram1102_run : box27686_21_gram1098_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_21_gram1102_run0 :=
  box27686_21_gram1102_run0_eq

private def box27686_21_gram1102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1102_run0 0 0 1 10 (82107188418114) false).map Grid.toRows)
private def box27686_21_gram1102_left : Option (Grid 12) := box27686_21_gram1102_leftRows.map Grid.ofRows
private theorem box27686_21_gram1102_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1102_run0 0 0 1 10 (82107188418114) false = box27686_21_gram1102_left := by decide +kernel

private def box27686_21_gram1102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1102_run0 0 0 1 10 (82107188418114) true).map Grid.toRows)
private def box27686_21_gram1102_right : Option (Grid 12) := box27686_21_gram1102_rightRows.map Grid.ofRows
private theorem box27686_21_gram1102_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1102_run0 0 0 1 10 (82107188418114) true = box27686_21_gram1102_right := by decide +kernel

private def box27686_21_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1102_left.bind (run row27686Orientation.signs 8 0x76536372765363725471537175a1a471))).map Grid.toRows)
private def box27686_21_gram1103_run0 : Option (Grid 12) := box27686_21_gram1103_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1103_run0_eq : (box27686_21_gram1102_left.bind (run row27686Orientation.signs 8 0x76536372765363725471537175a1a471)) = box27686_21_gram1103_run0 := by decide +kernel

private theorem box27686_21_gram1103_run : box27686_21_gram1102_left.bind (run row27686Orientation.signs 8 0x76536372765363725471537175a1a471) = box27686_21_gram1103_run0 :=
  box27686_21_gram1103_run0_eq

private def box27686_21_gram1103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1103_run0 0 0 3 7 (95129900223887) false).map Grid.toRows)
private def box27686_21_gram1103_left : Option (Grid 12) := box27686_21_gram1103_leftRows.map Grid.ofRows
private theorem box27686_21_gram1103_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1103_run0 0 0 3 7 (95129900223887) false = box27686_21_gram1103_left := by decide +kernel

private def box27686_21_gram1103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1103_run0 0 0 3 7 (95129900223887) true).map Grid.toRows)
private def box27686_21_gram1103_right : Option (Grid 12) := box27686_21_gram1103_rightRows.map Grid.ofRows
private theorem box27686_21_gram1103_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1103_run0 0 0 3 7 (95129900223887) true = box27686_21_gram1103_right := by decide +kernel

private def box27686_21_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1103_left.bind (run row27686Orientation.signs 23 0x9783983061a58073a6537653635252738173217387a1405163703270a0735073765363726072a371537170313270))).map Grid.toRows)
private def box27686_21_gram1104_run0 : Option (Grid 12) := box27686_21_gram1104_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1104_run0_eq : (box27686_21_gram1103_left.bind (run row27686Orientation.signs 23 0x9783983061a58073a6537653635252738173217387a1405163703270a0735073765363726072a371537170313270)) = box27686_21_gram1104_run0 := by decide +kernel

private theorem box27686_21_gram1104_run : box27686_21_gram1103_left.bind (run row27686Orientation.signs 23 0x9783983061a58073a6537653635252738173217387a1405163703270a0735073765363726072a371537170313270) = box27686_21_gram1104_run0 :=
  box27686_21_gram1104_run0_eq

private def box27686_21_gram1104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1104_run0 0 0 1 7 (-30666260814936) false).map Grid.toRows)
private def box27686_21_gram1104_left : Option (Grid 12) := box27686_21_gram1104_leftRows.map Grid.ofRows
private theorem box27686_21_gram1104_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1104_run0 0 0 1 7 (-30666260814936) false = box27686_21_gram1104_left := by decide +kernel

private def box27686_21_gram1104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1104_run0 0 0 1 7 (-30666260814936) true).map Grid.toRows)
private def box27686_21_gram1104_right : Option (Grid 12) := box27686_21_gram1104_rightRows.map Grid.ofRows
private theorem box27686_21_gram1104_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1104_run0 0 0 1 7 (-30666260814936) true = box27686_21_gram1104_right := by decide +kernel

private def box27686_21_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1104_left.bind (run row27686Orientation.signs 32 0x764176216490648086b996b896a564a5a68561756084a97484938673857321738073a65398436352763287a184a1547163715371437140519541327043a764a561759174a98397839183527391738173607287a175a1a4715471a3715371703184a08490))).map Grid.toRows)
private def box27686_21_gram1105_run0 : Option (Grid 12) := box27686_21_gram1105_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1105_run0_eq : (box27686_21_gram1104_left.bind (run row27686Orientation.signs 32 0x764176216490648086b996b896a564a5a68561756084a97484938673857321738073a65398436352763287a184a1547163715371437140519541327043a764a561759174a98397839183527391738173607287a175a1a4715471a3715371703184a08490)) = box27686_21_gram1105_run0 := by decide +kernel

private def box27686_21_gram1105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1105_run0.bind (run row27686Orientation.signs 18 0x764176216490648086b996b896a564a5a68561756084a97484938673857321738073a653))).map Grid.toRows)
private def box27686_21_gram1105_run32 : Option (Grid 12) := box27686_21_gram1105_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1105_run32_eq : (box27686_21_gram1105_run0.bind (run row27686Orientation.signs 18 0x764176216490648086b996b896a564a5a68561756084a97484938673857321738073a653)) = box27686_21_gram1105_run32 := by decide +kernel

private theorem box27686_21_gram1105_run : box27686_21_gram1104_left.bind (run row27686Orientation.signs 50 0x764176216490648086b996b896a564a5a68561756084a97484938673857321738073a65398436352763287a184a1547163715371437140519541327043a764a561759174a98397839183527391738173607287a175a1a4715471a3715371703184a08490) = box27686_21_gram1105_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x764176216490648086b996b896a564a5a68561756084a97484938673857321738073a65398436352763287a184a1547163715371437140519541327043a764a561759174a98397839183527391738173607287a175a1a4715471a3715371703184a08490 box27686_21_gram1105_run0_eq (box27686_21_gram1105_run32_eq)

def box27686_21_gram1105 : Tree 12 := .close 50 0x764176216490648086b996b896a564a5a68561756084a97484938673857321738073a65398436352763287a184a1547163715371437140519541327043a764a561759174a98397839183527391738173607287a175a1a4715471a3715371703184a08490
private theorem box27686_21_gram1105_checked : box27686_21_gram1105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1104_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1105_run (by decide +kernel)

private def box27686_21_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1104_right.bind (run row27686Orientation.signs 30 0x98b69675978387a1867195417621983096b86175817321738073914387a18671547176213270983043a7617581732173807387a175a1437170317621))).map Grid.toRows)
private def box27686_21_gram1106_run0 : Option (Grid 12) := box27686_21_gram1106_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1106_run0_eq : (box27686_21_gram1104_right.bind (run row27686Orientation.signs 30 0x98b69675978387a1867195417621983096b86175817321738073914387a18671547176213270983043a7617581732173807387a175a1437170317621)) = box27686_21_gram1106_run0 := by decide +kernel

private theorem box27686_21_gram1106_run : box27686_21_gram1104_right.bind (run row27686Orientation.signs 30 0x98b69675978387a1867195417621983096b86175817321738073914387a18671547176213270983043a7617581732173807387a175a1437170317621) = box27686_21_gram1106_run0 :=
  box27686_21_gram1106_run0_eq

def box27686_21_gram1106 : Tree 12 := .close 30 0x98b69675978387a1867195417621983096b86175817321738073914387a18671547176213270983043a7617581732173807387a175a1437170317621
private theorem box27686_21_gram1106_checked : box27686_21_gram1106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1104_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1106_run (by decide +kernel)

def box27686_21_gram1104 : Tree 12 := .split 23 0x9783983061a58073a6537653635252738173217387a1405163703270a0735073765363726072a371537170313270 1 7 (-30666260814936) box27686_21_gram1105 box27686_21_gram1106
private theorem box27686_21_gram1104_checked : box27686_21_gram1104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1103_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1104_run box27686_21_gram1104_left_eq box27686_21_gram1104_right_eq box27686_21_gram1105_checked box27686_21_gram1106_checked

private def box27686_21_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1103_right.bind (run row27686Orientation.signs 4 0x7653637260727031))).map Grid.toRows)
private def box27686_21_gram1107_run0 : Option (Grid 12) := box27686_21_gram1107_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1107_run0_eq : (box27686_21_gram1103_right.bind (run row27686Orientation.signs 4 0x7653637260727031)) = box27686_21_gram1107_run0 := by decide +kernel

private theorem box27686_21_gram1107_run : box27686_21_gram1103_right.bind (run row27686Orientation.signs 4 0x7653637260727031) = box27686_21_gram1107_run0 :=
  box27686_21_gram1107_run0_eq

private def box27686_21_gram1107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1107_run0 0 0 1 7 (-30666260814936) false).map Grid.toRows)
private def box27686_21_gram1107_left : Option (Grid 12) := box27686_21_gram1107_leftRows.map Grid.ofRows
private theorem box27686_21_gram1107_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1107_run0 0 0 1 7 (-30666260814936) false = box27686_21_gram1107_left := by decide +kernel

private def box27686_21_gram1107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1107_run0 0 0 1 7 (-30666260814936) true).map Grid.toRows)
private def box27686_21_gram1107_right : Option (Grid 12) := box27686_21_gram1107_rightRows.map Grid.ofRows
private theorem box27686_21_gram1107_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1107_run0 0 0 1 7 (-30666260814936) true = box27686_21_gram1107_right := by decide +kernel

private def box27686_21_gram1108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1107_left.bind (run row27686Orientation.signs 32 0x98b6967597839753984386719541762184a096b861758193867361732173914376324371405163703270983043a7a073807350737653607287a175a1a4715471a371637170316370))).map Grid.toRows)
private def box27686_21_gram1108_run0 : Option (Grid 12) := box27686_21_gram1108_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1108_run0_eq : (box27686_21_gram1107_left.bind (run row27686Orientation.signs 32 0x98b6967597839753984386719541762184a096b861758193867361732173914376324371405163703270983043a7a073807350737653607287a175a1a4715471a371637170316370)) = box27686_21_gram1108_run0 := by decide +kernel

private def box27686_21_gram1108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1108_run0.bind (run row27686Orientation.signs 4 0x98b6967597839753))).map Grid.toRows)
private def box27686_21_gram1108_run32 : Option (Grid 12) := box27686_21_gram1108_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1108_run32_eq : (box27686_21_gram1108_run0.bind (run row27686Orientation.signs 4 0x98b6967597839753)) = box27686_21_gram1108_run32 := by decide +kernel

private theorem box27686_21_gram1108_run : box27686_21_gram1107_left.bind (run row27686Orientation.signs 36 0x98b6967597839753984386719541762184a096b861758193867361732173914376324371405163703270983043a7a073807350737653607287a175a1a4715471a371637170316370) = box27686_21_gram1108_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x98b6967597839753984386719541762184a096b861758193867361732173914376324371405163703270983043a7a073807350737653607287a175a1a4715471a371637170316370 box27686_21_gram1108_run0_eq (box27686_21_gram1108_run32_eq)

def box27686_21_gram1108 : Tree 12 := .close 36 0x98b6967597839753984386719541762184a096b861758193867361732173914376324371405163703270983043a7a073807350737653607287a175a1a4715471a371637170316370
private theorem box27686_21_gram1108_checked : box27686_21_gram1108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1107_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1108_run (by decide +kernel)

private def box27686_21_gram1109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1107_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978387a1867195417621983096b861758673817361732173807391436352763287a154716371537163703270983043a761755273817380737653607287a175a1a471a371537170316370))).map Grid.toRows)
private def box27686_21_gram1109_run0 : Option (Grid 12) := box27686_21_gram1109_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1109_run0_eq : (box27686_21_gram1107_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978387a1867195417621983096b861758673817361732173807391436352763287a154716371537163703270983043a761755273817380737653607287a175a1a471a371537170316370)) = box27686_21_gram1109_run0 := by decide +kernel

private def box27686_21_gram1109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1109_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b696756375978387a1867195417621))).map Grid.toRows)
private def box27686_21_gram1109_run32 : Option (Grid 12) := box27686_21_gram1109_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1109_run32_eq : (box27686_21_gram1109_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b696756375978387a1867195417621)) = box27686_21_gram1109_run32 := by decide +kernel

private theorem box27686_21_gram1109_run : box27686_21_gram1107_right.bind (run row27686Orientation.signs 43 0x63b996b8b39898b696756375978387a1867195417621983096b861758673817361732173807391436352763287a154716371537163703270983043a761755273817380737653607287a175a1a471a371537170316370) = box27686_21_gram1109_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x63b996b8b39898b696756375978387a1867195417621983096b861758673817361732173807391436352763287a154716371537163703270983043a761755273817380737653607287a175a1a471a371537170316370 box27686_21_gram1109_run0_eq (box27686_21_gram1109_run32_eq)

def box27686_21_gram1109 : Tree 12 := .close 43 0x63b996b8b39898b696756375978387a1867195417621983096b861758673817361732173807391436352763287a154716371537163703270983043a761755273817380737653607287a175a1a471a371537170316370
private theorem box27686_21_gram1109_checked : box27686_21_gram1109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1107_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1109_run (by decide +kernel)

def box27686_21_gram1107 : Tree 12 := .split 4 0x7653637260727031 1 7 (-30666260814936) box27686_21_gram1108 box27686_21_gram1109
private theorem box27686_21_gram1107_checked : box27686_21_gram1107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1103_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1107_run box27686_21_gram1107_left_eq box27686_21_gram1107_right_eq box27686_21_gram1108_checked box27686_21_gram1109_checked

def box27686_21_gram1103 : Tree 12 := .split 8 0x76536372765363725471537175a1a471 3 7 (95129900223887) box27686_21_gram1104 box27686_21_gram1107
private theorem box27686_21_gram1103_checked : box27686_21_gram1103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1102_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1103_run box27686_21_gram1103_left_eq box27686_21_gram1103_right_eq box27686_21_gram1104_checked box27686_21_gram1107_checked

private def box27686_21_gram1110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1102_right.bind (run row27686Orientation.signs 3 0x547175a1a471))).map Grid.toRows)
private def box27686_21_gram1110_run0 : Option (Grid 12) := box27686_21_gram1110_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1110_run0_eq : (box27686_21_gram1102_right.bind (run row27686Orientation.signs 3 0x547175a1a471)) = box27686_21_gram1110_run0 := by decide +kernel

private theorem box27686_21_gram1110_run : box27686_21_gram1102_right.bind (run row27686Orientation.signs 3 0x547175a1a471) = box27686_21_gram1110_run0 :=
  box27686_21_gram1110_run0_eq

private def box27686_21_gram1110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1110_run0 0 0 3 7 (95129900223887) false).map Grid.toRows)
private def box27686_21_gram1110_left : Option (Grid 12) := box27686_21_gram1110_leftRows.map Grid.ofRows
private theorem box27686_21_gram1110_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1110_run0 0 0 3 7 (95129900223887) false = box27686_21_gram1110_left := by decide +kernel

private def box27686_21_gram1110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1110_run0 0 0 3 7 (95129900223887) true).map Grid.toRows)
private def box27686_21_gram1110_right : Option (Grid 12) := box27686_21_gram1110_rightRows.map Grid.ofRows
private theorem box27686_21_gram1110_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1110_run0 0 0 3 7 (95129900223887) true = box27686_21_gram1110_right := by decide +kernel

private def box27686_21_gram1111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1110_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621983096b861759783807387a186717621983061758173807387a1762161a58173a6537653635287a16320527321739143327043a76072a37153717031))).map Grid.toRows)
private def box27686_21_gram1111_run0 : Option (Grid 12) := box27686_21_gram1111_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1111_run0_eq : (box27686_21_gram1110_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621983096b861759783807387a186717621983061758173807387a1762161a58173a6537653635287a16320527321739143327043a76072a37153717031)) = box27686_21_gram1111_run0 := by decide +kernel

private def box27686_21_gram1111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1111_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69671))).map Grid.toRows)
private def box27686_21_gram1111_run32 : Option (Grid 12) := box27686_21_gram1111_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1111_run32_eq : (box27686_21_gram1111_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69671)) = box27686_21_gram1111_run32 := by decide +kernel

private theorem box27686_21_gram1111_run : box27686_21_gram1110_left.bind (run row27686Orientation.signs 36 0x86b996b898b6967186717621983096b861759783807387a186717621983061758173807387a1762161a58173a6537653635287a16320527321739143327043a76072a37153717031) = box27686_21_gram1111_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b898b6967186717621983096b861759783807387a186717621983061758173807387a1762161a58173a6537653635287a16320527321739143327043a76072a37153717031 box27686_21_gram1111_run0_eq (box27686_21_gram1111_run32_eq)

def box27686_21_gram1111 : Tree 12 := .close 36 0x86b996b898b6967186717621983096b861759783807387a186717621983061758173807387a1762161a58173a6537653635287a16320527321739143327043a76072a37153717031
private theorem box27686_21_gram1111_checked : box27686_21_gram1111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1110_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1111_run (by decide +kernel)

private def box27686_21_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1110_right.bind (run row27686Orientation.signs 18 0x84a0849098306320a27381732173807387a1405150313270a07350736072a37153717031))).map Grid.toRows)
private def box27686_21_gram1112_run0 : Option (Grid 12) := box27686_21_gram1112_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1112_run0_eq : (box27686_21_gram1110_right.bind (run row27686Orientation.signs 18 0x84a0849098306320a27381732173807387a1405150313270a07350736072a37153717031)) = box27686_21_gram1112_run0 := by decide +kernel

private theorem box27686_21_gram1112_run : box27686_21_gram1110_right.bind (run row27686Orientation.signs 18 0x84a0849098306320a27381732173807387a1405150313270a07350736072a37153717031) = box27686_21_gram1112_run0 :=
  box27686_21_gram1112_run0_eq

private def box27686_21_gram1112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1112_run0 0 0 1 7 (-30666260814936) false).map Grid.toRows)
private def box27686_21_gram1112_left : Option (Grid 12) := box27686_21_gram1112_leftRows.map Grid.ofRows
private theorem box27686_21_gram1112_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1112_run0 0 0 1 7 (-30666260814936) false = box27686_21_gram1112_left := by decide +kernel

private def box27686_21_gram1112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1112_run0 0 0 1 7 (-30666260814936) true).map Grid.toRows)
private def box27686_21_gram1112_right : Option (Grid 12) := box27686_21_gram1112_rightRows.map Grid.ofRows
private theorem box27686_21_gram1112_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1112_run0 0 0 1 7 (-30666260814936) true = box27686_21_gram1112_right := by decide +kernel

private def box27686_21_gram1113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1112_left.bind (run row27686Orientation.signs 32 0x98b696758675978385739753984387a195418541762184a096b861a58193817321738073a6537653984391436352547153714371405184a03270864043a787a35273a0738073507364536472a072607287a175a184a142a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_21_gram1113_run0 : Option (Grid 12) := box27686_21_gram1113_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1113_run0_eq : (box27686_21_gram1112_left.bind (run row27686Orientation.signs 32 0x98b696758675978385739753984387a195418541762184a096b861a58193817321738073a6537653984391436352547153714371405184a03270864043a787a35273a0738073507364536472a072607287a175a184a142a1a4715471a3716371537143717031)) = box27686_21_gram1113_run0 := by decide +kernel

private def box27686_21_gram1113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1113_run0.bind (run row27686Orientation.signs 19 0x98b696758675978385739753984387a195418541762184a096b861a58193817321738073a653))).map Grid.toRows)
private def box27686_21_gram1113_run32 : Option (Grid 12) := box27686_21_gram1113_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1113_run32_eq : (box27686_21_gram1113_run0.bind (run row27686Orientation.signs 19 0x98b696758675978385739753984387a195418541762184a096b861a58193817321738073a653)) = box27686_21_gram1113_run32 := by decide +kernel

private theorem box27686_21_gram1113_run : box27686_21_gram1112_left.bind (run row27686Orientation.signs 51 0x98b696758675978385739753984387a195418541762184a096b861a58193817321738073a6537653984391436352547153714371405184a03270864043a787a35273a0738073507364536472a072607287a175a184a142a1a4715471a3716371537143717031) = box27686_21_gram1113_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x98b696758675978385739753984387a195418541762184a096b861a58193817321738073a6537653984391436352547153714371405184a03270864043a787a35273a0738073507364536472a072607287a175a184a142a1a4715471a3716371537143717031 box27686_21_gram1113_run0_eq (box27686_21_gram1113_run32_eq)

def box27686_21_gram1113 : Tree 12 := .close 51 0x98b696758675978385739753984387a195418541762184a096b861a58193817321738073a6537653984391436352547153714371405184a03270864043a787a35273a0738073507364536472a072607287a175a184a142a1a4715471a3716371537143717031
private theorem box27686_21_gram1113_checked : box27686_21_gram1113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1112_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1113_run (by decide +kernel)

private def box27686_21_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1112_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759783857387a195417621983096b886a561a58573817321738073a65376539143635287a154715371327061755273817387a175a1a371537143717031))).map Grid.toRows)
private def box27686_21_gram1114_run0 : Option (Grid 12) := box27686_21_gram1114_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1114_run0_eq : (box27686_21_gram1112_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759783857387a195417621983096b886a561a58573817321738073a65376539143635287a154715371327061755273817387a175a1a371537143717031)) = box27686_21_gram1114_run0 := by decide +kernel

private def box27686_21_gram1114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1114_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6))).map Grid.toRows)
private def box27686_21_gram1114_run32 : Option (Grid 12) := box27686_21_gram1114_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1114_run32_eq : (box27686_21_gram1114_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6)) = box27686_21_gram1114_run32 := by decide +kernel

private theorem box27686_21_gram1114_run : box27686_21_gram1112_right.bind (run row27686Orientation.signs 35 0x86b996b898b6967586759783857387a195417621983096b886a561a58573817321738073a65376539143635287a154715371327061755273817387a175a1a371537143717031) = box27686_21_gram1114_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x86b996b898b6967586759783857387a195417621983096b886a561a58573817321738073a65376539143635287a154715371327061755273817387a175a1a371537143717031 box27686_21_gram1114_run0_eq (box27686_21_gram1114_run32_eq)

def box27686_21_gram1114 : Tree 12 := .close 35 0x86b996b898b6967586759783857387a195417621983096b886a561a58573817321738073a65376539143635287a154715371327061755273817387a175a1a371537143717031
private theorem box27686_21_gram1114_checked : box27686_21_gram1114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1112_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1114_run (by decide +kernel)

def box27686_21_gram1112 : Tree 12 := .split 18 0x84a0849098306320a27381732173807387a1405150313270a07350736072a37153717031 1 7 (-30666260814936) box27686_21_gram1113 box27686_21_gram1114
private theorem box27686_21_gram1112_checked : box27686_21_gram1112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1110_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1112_run box27686_21_gram1112_left_eq box27686_21_gram1112_right_eq box27686_21_gram1113_checked box27686_21_gram1114_checked

def box27686_21_gram1110 : Tree 12 := .split 3 0x547175a1a471 3 7 (95129900223887) box27686_21_gram1111 box27686_21_gram1112
private theorem box27686_21_gram1110_checked : box27686_21_gram1110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1102_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1110_run box27686_21_gram1110_left_eq box27686_21_gram1110_right_eq box27686_21_gram1111_checked box27686_21_gram1112_checked

def box27686_21_gram1102 : Tree 12 := .split 2 0x32707031 1 10 (82107188418114) box27686_21_gram1103 box27686_21_gram1110
private theorem box27686_21_gram1102_checked : box27686_21_gram1102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1098_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1102_run box27686_21_gram1102_left_eq box27686_21_gram1102_right_eq box27686_21_gram1103_checked box27686_21_gram1110_checked

def box27686_21_gram1098 : Tree 12 := .split 3 0x923032707031 1 7 (-36381919437511) box27686_21_gram1099 box27686_21_gram1102
theorem box27686_21_gram1098_checked : box27686_21_gram1098.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1097_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1098_run box27686_21_gram1098_left_eq box27686_21_gram1098_right_eq box27686_21_gram1099_checked box27686_21_gram1102_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
