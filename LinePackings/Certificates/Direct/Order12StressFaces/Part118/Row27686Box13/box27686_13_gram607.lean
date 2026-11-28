module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_13_gram607_run : box27686_13_gram593_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram593_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram593_right

private def box27686_13_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram593_right 0 0 1 7 (-43826215105810) false).map Grid.toRows)
private def box27686_13_gram607_left : Option (Grid 12) := box27686_13_gram607_leftRows.map Grid.ofRows
private theorem box27686_13_gram607_left_eq : splitChild? row27686Orientation.signs box27686_13_gram593_right 0 0 1 7 (-43826215105810) false = box27686_13_gram607_left := by decide +kernel

private def box27686_13_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram593_right 0 0 1 7 (-43826215105810) true).map Grid.toRows)
private def box27686_13_gram607_right : Option (Grid 12) := box27686_13_gram607_rightRows.map Grid.ofRows
private theorem box27686_13_gram607_right_eq : splitChild? row27686Orientation.signs box27686_13_gram593_right 0 0 1 7 (-43826215105810) true = box27686_13_gram607_right := by decide +kernel

private def box27686_13_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram607_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_13_gram608_run0 : Option (Grid 12) := box27686_13_gram608_run0Rows.map Grid.ofRows
private theorem box27686_13_gram608_run0_eq : (box27686_13_gram607_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_13_gram608_run0 := by decide +kernel

private theorem box27686_13_gram608_run : box27686_13_gram607_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_13_gram608_run0 :=
  box27686_13_gram608_run0_eq

private def box27686_13_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram608_run0 0 0 1 10 (90268420643304) false).map Grid.toRows)
private def box27686_13_gram608_left : Option (Grid 12) := box27686_13_gram608_leftRows.map Grid.ofRows
private theorem box27686_13_gram608_left_eq : splitChild? row27686Orientation.signs box27686_13_gram608_run0 0 0 1 10 (90268420643304) false = box27686_13_gram608_left := by decide +kernel

private def box27686_13_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram608_run0 0 0 1 10 (90268420643304) true).map Grid.toRows)
private def box27686_13_gram608_right : Option (Grid 12) := box27686_13_gram608_rightRows.map Grid.ofRows
private theorem box27686_13_gram608_right_eq : splitChild? row27686Orientation.signs box27686_13_gram608_run0 0 0 1 10 (90268420643304) true = box27686_13_gram608_right := by decide +kernel

private def box27686_13_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram608_left.bind (run row27686Orientation.signs 32 0xa871874184909840409884a781a7a487809471848174807387a19871a4718471874197319031703140318490984071849174819397839173807387a143918091408198718471437187419731903170318490981071849174819397839173807387a19031849098409174819397839173807387a184a18091a4819031849098109174819397838473807387a19031403198108193917380914371981091749783807387a1439191809810917497839810917497838173807387a1984084a78173807387a1a471))).map Grid.toRows)
private def box27686_13_gram609_run0 : Option (Grid 12) := box27686_13_gram609_run0Rows.map Grid.ofRows
private theorem box27686_13_gram609_run0_eq : (box27686_13_gram608_left.bind (run row27686Orientation.signs 32 0xa871874184909840409884a781a7a487809471848174807387a19871a4718471874197319031703140318490984071849174819397839173807387a143918091408198718471437187419731903170318490981071849174819397839173807387a19031849098409174819397839173807387a184a18091a4819031849098109174819397838473807387a19031403198108193917380914371981091749783807387a1439191809810917497839810917497838173807387a1984084a78173807387a1a471)) = box27686_13_gram609_run0 := by decide +kernel

private def box27686_13_gram609_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram609_run0.bind (run row27686Orientation.signs 32 0xa871874184909840409884a781a7a487809471848174807387a19871a4718471874197319031703140318490984071849174819397839173807387a143918091408198718471437187419731903170318490981071849174819397839173807387a19031849098409174819397839173807387a184a18091a481903184909810917481939783))).map Grid.toRows)
private def box27686_13_gram609_run32 : Option (Grid 12) := box27686_13_gram609_run32Rows.map Grid.ofRows
private theorem box27686_13_gram609_run32_eq : (box27686_13_gram609_run0.bind (run row27686Orientation.signs 32 0xa871874184909840409884a781a7a487809471848174807387a19871a4718471874197319031703140318490984071849174819397839173807387a143918091408198718471437187419731903170318490981071849174819397839173807387a19031849098409174819397839173807387a184a18091a481903184909810917481939783)) = box27686_13_gram609_run32 := by decide +kernel

private def box27686_13_gram609_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram609_run32.bind (run row27686Orientation.signs 32 0xa871874184909840409884a781a7a487809471848174807387a19871a4718471874197319031703140318490984071849174819397839173807387a143918091408198718471))).map Grid.toRows)
private def box27686_13_gram609_run64 : Option (Grid 12) := box27686_13_gram609_run64Rows.map Grid.ofRows
private theorem box27686_13_gram609_run64_eq : (box27686_13_gram609_run32.bind (run row27686Orientation.signs 32 0xa871874184909840409884a781a7a487809471848174807387a19871a4718471874197319031703140318490984071849174819397839173807387a143918091408198718471)) = box27686_13_gram609_run64 := by decide +kernel

private def box27686_13_gram609_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram609_run64.bind (run row27686Orientation.signs 3 0xa87187418490))).map Grid.toRows)
private def box27686_13_gram609_run96 : Option (Grid 12) := box27686_13_gram609_run96Rows.map Grid.ofRows
private theorem box27686_13_gram609_run96_eq : (box27686_13_gram609_run64.bind (run row27686Orientation.signs 3 0xa87187418490)) = box27686_13_gram609_run96 := by decide +kernel

private theorem box27686_13_gram609_run : box27686_13_gram608_left.bind (run row27686Orientation.signs 99 0xa871874184909840409884a781a7a487809471848174807387a19871a4718471874197319031703140318490984071849174819397839173807387a143918091408198718471437187419731903170318490981071849174819397839173807387a19031849098409174819397839173807387a184a18091a4819031849098109174819397838473807387a19031403198108193917380914371981091749783807387a1439191809810917497839810917497838173807387a1984084a78173807387a1a471) = box27686_13_gram609_run96 :=
  run_from_eq row27686Orientation.signs 32 67 0xa871874184909840409884a781a7a487809471848174807387a19871a4718471874197319031703140318490984071849174819397839173807387a143918091408198718471437187419731903170318490981071849174819397839173807387a19031849098409174819397839173807387a184a18091a4819031849098109174819397838473807387a19031403198108193917380914371981091749783807387a1439191809810917497839810917497838173807387a1984084a78173807387a1a471 box27686_13_gram609_run0_eq (run_from_eq row27686Orientation.signs 32 35 0xa871874184909840409884a781a7a487809471848174807387a19871a4718471874197319031703140318490984071849174819397839173807387a143918091408198718471437187419731903170318490981071849174819397839173807387a19031849098409174819397839173807387a184a18091a481903184909810917481939783 box27686_13_gram609_run32_eq (run_from_eq row27686Orientation.signs 32 3 0xa871874184909840409884a781a7a487809471848174807387a19871a4718471874197319031703140318490984071849174819397839173807387a143918091408198718471 box27686_13_gram609_run64_eq (box27686_13_gram609_run96_eq)))

def box27686_13_gram609 : Tree 12 := .close 99 0xa871874184909840409884a781a7a487809471848174807387a19871a4718471874197319031703140318490984071849174819397839173807387a143918091408198718471437187419731903170318490981071849174819397839173807387a19031849098409174819397839173807387a184a18091a4819031849098109174819397838473807387a19031403198108193917380914371981091749783807387a1439191809810917497839810917497838173807387a1984084a78173807387a1a471
private theorem box27686_13_gram609_checked : box27686_13_gram609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram608_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram609_run (by decide +kernel)

private def box27686_13_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram608_right.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_13_gram610_run0 : Option (Grid 12) := box27686_13_gram610_run0Rows.map Grid.ofRows
private theorem box27686_13_gram610_run0_eq : (box27686_13_gram608_right.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_13_gram610_run0 := by decide +kernel

private theorem box27686_13_gram610_run : box27686_13_gram608_right.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_13_gram610_run0 :=
  box27686_13_gram610_run0_eq

private def box27686_13_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram610_run0 0 0 3 7 (50635630354203) false).map Grid.toRows)
private def box27686_13_gram610_left : Option (Grid 12) := box27686_13_gram610_leftRows.map Grid.ofRows
private theorem box27686_13_gram610_left_eq : splitChild? row27686Orientation.signs box27686_13_gram610_run0 0 0 3 7 (50635630354203) false = box27686_13_gram610_left := by decide +kernel

private def box27686_13_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram610_run0 0 0 3 7 (50635630354203) true).map Grid.toRows)
private def box27686_13_gram610_right : Option (Grid 12) := box27686_13_gram610_rightRows.map Grid.ofRows
private theorem box27686_13_gram610_right_eq : splitChild? row27686Orientation.signs box27686_13_gram610_run0 0 0 3 7 (50635630354203) true = box27686_13_gram610_right := by decide +kernel

private def box27686_13_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram610_left.bind (run row27686Orientation.signs 28 0x91749783817387a1984084938473817387a1817387a19840817387a18173807387a18473817387a19140817387a14031327087a343717031))).map Grid.toRows)
private def box27686_13_gram611_run0 : Option (Grid 12) := box27686_13_gram611_run0Rows.map Grid.ofRows
private theorem box27686_13_gram611_run0_eq : (box27686_13_gram610_left.bind (run row27686Orientation.signs 28 0x91749783817387a1984084938473817387a1817387a19840817387a18173807387a18473817387a19140817387a14031327087a343717031)) = box27686_13_gram611_run0 := by decide +kernel

private theorem box27686_13_gram611_run : box27686_13_gram610_left.bind (run row27686Orientation.signs 28 0x91749783817387a1984084938473817387a1817387a19840817387a18173807387a18473817387a19140817387a14031327087a343717031) = box27686_13_gram611_run0 :=
  box27686_13_gram611_run0_eq

private def box27686_13_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram611_run0 0 0 1 7 (-55436766490184) false).map Grid.toRows)
private def box27686_13_gram611_left : Option (Grid 12) := box27686_13_gram611_leftRows.map Grid.ofRows
private theorem box27686_13_gram611_left_eq : splitChild? row27686Orientation.signs box27686_13_gram611_run0 0 0 1 7 (-55436766490184) false = box27686_13_gram611_left := by decide +kernel

private def box27686_13_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram611_run0 0 0 1 7 (-55436766490184) true).map Grid.toRows)
private def box27686_13_gram611_right : Option (Grid 12) := box27686_13_gram611_rightRows.map Grid.ofRows
private theorem box27686_13_gram611_right_eq : splitChild? row27686Orientation.signs box27686_13_gram611_run0 0 0 1 7 (-55436766490184) true = box27686_13_gram611_right := by decide +kernel

private def box27686_13_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram611_left.bind (run row27686Orientation.signs 32 0x87a1874184908190981084a791749783807387a18091a481874190319174819397839873917387a187419731403184a09174849397838173a07387a19871a471a371437197317031))).map Grid.toRows)
private def box27686_13_gram612_run0 : Option (Grid 12) := box27686_13_gram612_run0Rows.map Grid.ofRows
private theorem box27686_13_gram612_run0_eq : (box27686_13_gram611_left.bind (run row27686Orientation.signs 32 0x87a1874184908190981084a791749783807387a18091a481874190319174819397839873917387a187419731403184a09174849397838173a07387a19871a471a371437197317031)) = box27686_13_gram612_run0 := by decide +kernel

private def box27686_13_gram612_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram612_run0.bind (run row27686Orientation.signs 4 0x87a1874184908190))).map Grid.toRows)
private def box27686_13_gram612_run32 : Option (Grid 12) := box27686_13_gram612_run32Rows.map Grid.ofRows
private theorem box27686_13_gram612_run32_eq : (box27686_13_gram612_run0.bind (run row27686Orientation.signs 4 0x87a1874184908190)) = box27686_13_gram612_run32 := by decide +kernel

private theorem box27686_13_gram612_run : box27686_13_gram611_left.bind (run row27686Orientation.signs 36 0x87a1874184908190981084a791749783807387a18091a481874190319174819397839873917387a187419731403184a09174849397838173a07387a19871a471a371437197317031) = box27686_13_gram612_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x87a1874184908190981084a791749783807387a18091a481874190319174819397839873917387a187419731403184a09174849397838173a07387a19871a471a371437197317031 box27686_13_gram612_run0_eq (box27686_13_gram612_run32_eq)

def box27686_13_gram612 : Tree 12 := .close 36 0x87a1874184908190981084a791749783807387a18091a481874190319174819397839873917387a187419731403184a09174849397838173a07387a19871a471a371437197317031
private theorem box27686_13_gram612_checked : box27686_13_gram612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram611_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram612_run (by decide +kernel)

private def box27686_13_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram611_right.bind (run row27686Orientation.signs 32 0x7632769196719731914063b961a996b8b39861a5a685a97491749783857387a18571a6218621984061a5a2738273817321738073a6537653635287a18471874190319140321091748493a983978352738173217387a184a153718741403198402130632032108493847381732173607287a175a19871a471a3714371973170312130))).map Grid.toRows)
private def box27686_13_gram613_run0 : Option (Grid 12) := box27686_13_gram613_run0Rows.map Grid.ofRows
private theorem box27686_13_gram613_run0_eq : (box27686_13_gram611_right.bind (run row27686Orientation.signs 32 0x7632769196719731914063b961a996b8b39861a5a685a97491749783857387a18571a6218621984061a5a2738273817321738073a6537653635287a18471874190319140321091748493a983978352738173217387a184a153718741403198402130632032108493847381732173607287a175a19871a471a3714371973170312130)) = box27686_13_gram613_run0 := by decide +kernel

private def box27686_13_gram613_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram613_run0.bind (run row27686Orientation.signs 32 0x7632769196719731914063b961a996b8b39861a5a685a97491749783857387a18571a6218621984061a5a2738273817321738073a6537653635287a1847187419031))).map Grid.toRows)
private def box27686_13_gram613_run32 : Option (Grid 12) := box27686_13_gram613_run32Rows.map Grid.ofRows
private theorem box27686_13_gram613_run32_eq : (box27686_13_gram613_run0.bind (run row27686Orientation.signs 32 0x7632769196719731914063b961a996b8b39861a5a685a97491749783857387a18571a6218621984061a5a2738273817321738073a6537653635287a1847187419031)) = box27686_13_gram613_run32 := by decide +kernel

private def box27686_13_gram613_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram613_run32.bind (run row27686Orientation.signs 1 0x7632))).map Grid.toRows)
private def box27686_13_gram613_run64 : Option (Grid 12) := box27686_13_gram613_run64Rows.map Grid.ofRows
private theorem box27686_13_gram613_run64_eq : (box27686_13_gram613_run32.bind (run row27686Orientation.signs 1 0x7632)) = box27686_13_gram613_run64 := by decide +kernel

private theorem box27686_13_gram613_run : box27686_13_gram611_right.bind (run row27686Orientation.signs 65 0x7632769196719731914063b961a996b8b39861a5a685a97491749783857387a18571a6218621984061a5a2738273817321738073a6537653635287a18471874190319140321091748493a983978352738173217387a184a153718741403198402130632032108493847381732173607287a175a19871a471a3714371973170312130) = box27686_13_gram613_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x7632769196719731914063b961a996b8b39861a5a685a97491749783857387a18571a6218621984061a5a2738273817321738073a6537653635287a18471874190319140321091748493a983978352738173217387a184a153718741403198402130632032108493847381732173607287a175a19871a471a3714371973170312130 box27686_13_gram613_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x7632769196719731914063b961a996b8b39861a5a685a97491749783857387a18571a6218621984061a5a2738273817321738073a6537653635287a1847187419031 box27686_13_gram613_run32_eq (box27686_13_gram613_run64_eq))

def box27686_13_gram613 : Tree 12 := .close 65 0x7632769196719731914063b961a996b8b39861a5a685a97491749783857387a18571a6218621984061a5a2738273817321738073a6537653635287a18471874190319140321091748493a983978352738173217387a184a153718741403198402130632032108493847381732173607287a175a19871a471a3714371973170312130
private theorem box27686_13_gram613_checked : box27686_13_gram613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram611_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram613_run (by decide +kernel)

def box27686_13_gram611 : Tree 12 := .split 28 0x91749783817387a1984084938473817387a1817387a19840817387a18173807387a18473817387a19140817387a14031327087a343717031 1 7 (-55436766490184) box27686_13_gram612 box27686_13_gram613
private theorem box27686_13_gram611_checked : box27686_13_gram611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram610_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram611_run box27686_13_gram611_left_eq box27686_13_gram611_right_eq box27686_13_gram612_checked box27686_13_gram613_checked

private def box27686_13_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram610_right.bind (run row27686Orientation.signs 10 0x9840849398408473807387a1403187a3a3714371))).map Grid.toRows)
private def box27686_13_gram614_run0 : Option (Grid 12) := box27686_13_gram614_run0Rows.map Grid.ofRows
private theorem box27686_13_gram614_run0_eq : (box27686_13_gram610_right.bind (run row27686Orientation.signs 10 0x9840849398408473807387a1403187a3a3714371)) = box27686_13_gram614_run0 := by decide +kernel

private theorem box27686_13_gram614_run : box27686_13_gram610_right.bind (run row27686Orientation.signs 10 0x9840849398408473807387a1403187a3a3714371) = box27686_13_gram614_run0 :=
  box27686_13_gram614_run0_eq

private def box27686_13_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram614_run0 0 0 1 7 (-55436766490184) false).map Grid.toRows)
private def box27686_13_gram614_left : Option (Grid 12) := box27686_13_gram614_leftRows.map Grid.ofRows
private theorem box27686_13_gram614_left_eq : splitChild? row27686Orientation.signs box27686_13_gram614_run0 0 0 1 7 (-55436766490184) false = box27686_13_gram614_left := by decide +kernel

private def box27686_13_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram614_run0 0 0 1 7 (-55436766490184) true).map Grid.toRows)
private def box27686_13_gram614_right : Option (Grid 12) := box27686_13_gram614_rightRows.map Grid.ofRows
private theorem box27686_13_gram614_right_eq : splitChild? row27686Orientation.signs box27686_13_gram614_run0 0 0 1 7 (-55436766490184) true = box27686_13_gram614_right := by decide +kernel

private def box27686_13_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram614_left.bind (run row27686Orientation.signs 28 0x87a18791973181909180981081a791749783807387a18741903191748493819397839173984384718741917484939783847387a143717031))).map Grid.toRows)
private def box27686_13_gram615_run0 : Option (Grid 12) := box27686_13_gram615_run0Rows.map Grid.ofRows
private theorem box27686_13_gram615_run0_eq : (box27686_13_gram614_left.bind (run row27686Orientation.signs 28 0x87a18791973181909180981081a791749783807387a18741903191748493819397839173984384718741917484939783847387a143717031)) = box27686_13_gram615_run0 := by decide +kernel

private theorem box27686_13_gram615_run : box27686_13_gram614_left.bind (run row27686Orientation.signs 28 0x87a18791973181909180981081a791749783807387a18741903191748493819397839173984384718741917484939783847387a143717031) = box27686_13_gram615_run0 :=
  box27686_13_gram615_run0_eq

def box27686_13_gram615 : Tree 12 := .close 28 0x87a18791973181909180981081a791749783807387a18741903191748493819397839173984384718741917484939783847387a143717031
private theorem box27686_13_gram615_checked : box27686_13_gram615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram614_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram615_run (by decide +kernel)

private def box27686_13_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram614_right.bind (run row27686Orientation.signs 32 0x52b6b2735273b781b5718741849098403210b398b19891748193978391732173807387a1b7818741903198403210b198b197b1849174b1938193978391732173807387a1b781847187419731903198403210b398b794b1849174b193819397832173807387a1847187419174819397839840917487a18471874184a09140849397838173807387a153714031327098108173a0738073914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_13_gram616_run0 : Option (Grid 12) := box27686_13_gram616_run0Rows.map Grid.ofRows
private theorem box27686_13_gram616_run0_eq : (box27686_13_gram614_right.bind (run row27686Orientation.signs 32 0x52b6b2735273b781b5718741849098403210b398b19891748193978391732173807387a1b7818741903198403210b198b197b1849174b1938193978391732173807387a1b781847187419731903198403210b398b794b1849174b193819397832173807387a1847187419174819397839840917487a18471874184a09140849397838173807387a153714031327098108173a0738073914387a175a1a471a37143717031)) = box27686_13_gram616_run0 := by decide +kernel

private def box27686_13_gram616_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram616_run0.bind (run row27686Orientation.signs 32 0x52b6b2735273b781b5718741849098403210b398b19891748193978391732173807387a1b7818741903198403210b198b197b1849174b1938193978391732173807387a1b781847187419731903198403210b398b794b1849174b1938193978321738073))).map Grid.toRows)
private def box27686_13_gram616_run32 : Option (Grid 12) := box27686_13_gram616_run32Rows.map Grid.ofRows
private theorem box27686_13_gram616_run32_eq : (box27686_13_gram616_run0.bind (run row27686Orientation.signs 32 0x52b6b2735273b781b5718741849098403210b398b19891748193978391732173807387a1b7818741903198403210b198b197b1849174b1938193978391732173807387a1b781847187419731903198403210b398b794b1849174b1938193978321738073)) = box27686_13_gram616_run32 := by decide +kernel

private def box27686_13_gram616_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram616_run32.bind (run row27686Orientation.signs 18 0x52b6b2735273b781b5718741849098403210b398b19891748193978391732173807387a1))).map Grid.toRows)
private def box27686_13_gram616_run64 : Option (Grid 12) := box27686_13_gram616_run64Rows.map Grid.ofRows
private theorem box27686_13_gram616_run64_eq : (box27686_13_gram616_run32.bind (run row27686Orientation.signs 18 0x52b6b2735273b781b5718741849098403210b398b19891748193978391732173807387a1)) = box27686_13_gram616_run64 := by decide +kernel

private theorem box27686_13_gram616_run : box27686_13_gram614_right.bind (run row27686Orientation.signs 82 0x52b6b2735273b781b5718741849098403210b398b19891748193978391732173807387a1b7818741903198403210b198b197b1849174b1938193978391732173807387a1b781847187419731903198403210b398b794b1849174b193819397832173807387a1847187419174819397839840917487a18471874184a09140849397838173807387a153714031327098108173a0738073914387a175a1a471a37143717031) = box27686_13_gram616_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x52b6b2735273b781b5718741849098403210b398b19891748193978391732173807387a1b7818741903198403210b198b197b1849174b1938193978391732173807387a1b781847187419731903198403210b398b794b1849174b193819397832173807387a1847187419174819397839840917487a18471874184a09140849397838173807387a153714031327098108173a0738073914387a175a1a471a37143717031 box27686_13_gram616_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x52b6b2735273b781b5718741849098403210b398b19891748193978391732173807387a1b7818741903198403210b198b197b1849174b1938193978391732173807387a1b781847187419731903198403210b398b794b1849174b1938193978321738073 box27686_13_gram616_run32_eq (box27686_13_gram616_run64_eq))

def box27686_13_gram616 : Tree 12 := .close 82 0x52b6b2735273b781b5718741849098403210b398b19891748193978391732173807387a1b7818741903198403210b198b197b1849174b1938193978391732173807387a1b781847187419731903198403210b398b794b1849174b193819397832173807387a1847187419174819397839840917487a18471874184a09140849397838173807387a153714031327098108173a0738073914387a175a1a471a37143717031
private theorem box27686_13_gram616_checked : box27686_13_gram616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram614_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram616_run (by decide +kernel)

def box27686_13_gram614 : Tree 12 := .split 10 0x9840849398408473807387a1403187a3a3714371 1 7 (-55436766490184) box27686_13_gram615 box27686_13_gram616
private theorem box27686_13_gram614_checked : box27686_13_gram614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram610_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram614_run box27686_13_gram614_left_eq box27686_13_gram614_right_eq box27686_13_gram615_checked box27686_13_gram616_checked

def box27686_13_gram610 : Tree 12 := .split 3 0x43a7a471a371 3 7 (50635630354203) box27686_13_gram611 box27686_13_gram614
private theorem box27686_13_gram610_checked : box27686_13_gram610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram608_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram610_run box27686_13_gram610_left_eq box27686_13_gram610_right_eq box27686_13_gram611_checked box27686_13_gram614_checked

def box27686_13_gram608 : Tree 12 := .split 2 0x84717031 1 10 (90268420643304) box27686_13_gram609 box27686_13_gram610
private theorem box27686_13_gram608_checked : box27686_13_gram608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram607_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram608_run box27686_13_gram608_left_eq box27686_13_gram608_right_eq box27686_13_gram609_checked box27686_13_gram610_checked

private def box27686_13_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram607_right.bind (run row27686Orientation.signs 15 0x213032106372213032102173213032102173213032102173213032102173))).map Grid.toRows)
private def box27686_13_gram617_run0 : Option (Grid 12) := box27686_13_gram617_run0Rows.map Grid.ofRows
private theorem box27686_13_gram617_run0_eq : (box27686_13_gram607_right.bind (run row27686Orientation.signs 15 0x213032106372213032102173213032102173213032102173213032102173)) = box27686_13_gram617_run0 := by decide +kernel

private theorem box27686_13_gram617_run : box27686_13_gram607_right.bind (run row27686Orientation.signs 15 0x213032106372213032102173213032102173213032102173213032102173) = box27686_13_gram617_run0 :=
  box27686_13_gram617_run0_eq

private def box27686_13_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram617_run0 0 0 1 10 (90268420643304) false).map Grid.toRows)
private def box27686_13_gram617_left : Option (Grid 12) := box27686_13_gram617_leftRows.map Grid.ofRows
private theorem box27686_13_gram617_left_eq : splitChild? row27686Orientation.signs box27686_13_gram617_run0 0 0 1 10 (90268420643304) false = box27686_13_gram617_left := by decide +kernel

private def box27686_13_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram617_run0 0 0 1 10 (90268420643304) true).map Grid.toRows)
private def box27686_13_gram617_right : Option (Grid 12) := box27686_13_gram617_rightRows.map Grid.ofRows
private theorem box27686_13_gram617_right_eq : splitChild? row27686Orientation.signs box27686_13_gram617_run0 0 0 1 10 (90268420643304) true = box27686_13_gram617_right := by decide +kernel

private def box27686_13_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram617_left.bind (run row27686Orientation.signs 6 0x765387a15371817387a175a1))).map Grid.toRows)
private def box27686_13_gram618_run0 : Option (Grid 12) := box27686_13_gram618_run0Rows.map Grid.ofRows
private theorem box27686_13_gram618_run0_eq : (box27686_13_gram617_left.bind (run row27686Orientation.signs 6 0x765387a15371817387a175a1)) = box27686_13_gram618_run0 := by decide +kernel

private theorem box27686_13_gram618_run : box27686_13_gram617_left.bind (run row27686Orientation.signs 6 0x765387a15371817387a175a1) = box27686_13_gram618_run0 :=
  box27686_13_gram618_run0_eq

private def box27686_13_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram618_run0 0 0 3 7 (50635630354203) false).map Grid.toRows)
private def box27686_13_gram618_left : Option (Grid 12) := box27686_13_gram618_leftRows.map Grid.ofRows
private theorem box27686_13_gram618_left_eq : splitChild? row27686Orientation.signs box27686_13_gram618_run0 0 0 3 7 (50635630354203) false = box27686_13_gram618_left := by decide +kernel

private def box27686_13_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram618_run0 0 0 3 7 (50635630354203) true).map Grid.toRows)
private def box27686_13_gram618_right : Option (Grid 12) := box27686_13_gram618_rightRows.map Grid.ofRows
private theorem box27686_13_gram618_right_eq : splitChild? row27686Orientation.signs box27686_13_gram618_run0 0 0 3 7 (50635630354203) true = box27686_13_gram618_right := by decide +kernel

private def box27686_13_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram618_left.bind (run row27686Orientation.signs 32 0x217521655273617375635263638253627632867182616387618763756175827381737632321063a8a6858573635287a185a18571a62186212130321061a5a27382735273817387a1a6212130321061a5a27381732173a653635287a121303210527381732173a3715371))).map Grid.toRows)
private def box27686_13_gram619_run0 : Option (Grid 12) := box27686_13_gram619_run0Rows.map Grid.ofRows
private theorem box27686_13_gram619_run0_eq : (box27686_13_gram618_left.bind (run row27686Orientation.signs 32 0x217521655273617375635263638253627632867182616387618763756175827381737632321063a8a6858573635287a185a18571a62186212130321061a5a27382735273817387a1a6212130321061a5a27381732173a653635287a121303210527381732173a3715371)) = box27686_13_gram619_run0 := by decide +kernel

private def box27686_13_gram619_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram619_run0.bind (run row27686Orientation.signs 21 0x217521655273617375635263638253627632867182616387618763756175827381737632321063a8a685))).map Grid.toRows)
private def box27686_13_gram619_run32 : Option (Grid 12) := box27686_13_gram619_run32Rows.map Grid.ofRows
private theorem box27686_13_gram619_run32_eq : (box27686_13_gram619_run0.bind (run row27686Orientation.signs 21 0x217521655273617375635263638253627632867182616387618763756175827381737632321063a8a685)) = box27686_13_gram619_run32 := by decide +kernel

private theorem box27686_13_gram619_run : box27686_13_gram618_left.bind (run row27686Orientation.signs 53 0x217521655273617375635263638253627632867182616387618763756175827381737632321063a8a6858573635287a185a18571a62186212130321061a5a27382735273817387a1a6212130321061a5a27381732173a653635287a121303210527381732173a3715371) = box27686_13_gram619_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x217521655273617375635263638253627632867182616387618763756175827381737632321063a8a6858573635287a185a18571a62186212130321061a5a27382735273817387a1a6212130321061a5a27381732173a653635287a121303210527381732173a3715371 box27686_13_gram619_run0_eq (box27686_13_gram619_run32_eq)

def box27686_13_gram619 : Tree 12 := .close 53 0x217521655273617375635263638253627632867182616387618763756175827381737632321063a8a6858573635287a185a18571a62186212130321061a5a27382735273817387a1a6212130321061a5a27381732173a653635287a121303210527381732173a3715371
private theorem box27686_13_gram619_checked : box27686_13_gram619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram618_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram619_run (by decide +kernel)

private def box27686_13_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram618_right.bind (run row27686Orientation.signs 9 0x983063203210527381732173807360727031))).map Grid.toRows)
private def box27686_13_gram620_run0 : Option (Grid 12) := box27686_13_gram620_run0Rows.map Grid.ofRows
private theorem box27686_13_gram620_run0_eq : (box27686_13_gram618_right.bind (run row27686Orientation.signs 9 0x983063203210527381732173807360727031)) = box27686_13_gram620_run0 := by decide +kernel

private theorem box27686_13_gram620_run : box27686_13_gram618_right.bind (run row27686Orientation.signs 9 0x983063203210527381732173807360727031) = box27686_13_gram620_run0 :=
  box27686_13_gram620_run0_eq

private def box27686_13_gram620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram620_run0 0 0 1 7 (-32215663721436) false).map Grid.toRows)
private def box27686_13_gram620_left : Option (Grid 12) := box27686_13_gram620_leftRows.map Grid.ofRows
private theorem box27686_13_gram620_left_eq : splitChild? row27686Orientation.signs box27686_13_gram620_run0 0 0 1 7 (-32215663721436) false = box27686_13_gram620_left := by decide +kernel

private def box27686_13_gram620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram620_run0 0 0 1 7 (-32215663721436) true).map Grid.toRows)
private def box27686_13_gram620_right : Option (Grid 12) := box27686_13_gram620_rightRows.map Grid.ofRows
private theorem box27686_13_gram620_right_eq : splitChild? row27686Orientation.signs box27686_13_gram620_run0 0 0 1 7 (-32215663721436) true = box27686_13_gram620_right := by decide +kernel

private def box27686_13_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram620_left.bind (run row27686Orientation.signs 32 0x70627681608186b961a960a996b896a561a5a685a974819395739173a65363529871957185719541973190318621918061a59174a983978385738273527381738073a653635287a198715371973191809174978352738173a07387a175a1a471a37153717031))).map Grid.toRows)
private def box27686_13_gram621_run0 : Option (Grid 12) := box27686_13_gram621_run0Rows.map Grid.ofRows
private theorem box27686_13_gram621_run0_eq : (box27686_13_gram620_left.bind (run row27686Orientation.signs 32 0x70627681608186b961a960a996b896a561a5a685a974819395739173a65363529871957185719541973190318621918061a59174a983978385738273527381738073a653635287a198715371973191809174978352738173a07387a175a1a471a37153717031)) = box27686_13_gram621_run0 := by decide +kernel

private def box27686_13_gram621_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram621_run0.bind (run row27686Orientation.signs 19 0x70627681608186b961a960a996b896a561a5a685a974819395739173a6536352987195718571))).map Grid.toRows)
private def box27686_13_gram621_run32 : Option (Grid 12) := box27686_13_gram621_run32Rows.map Grid.ofRows
private theorem box27686_13_gram621_run32_eq : (box27686_13_gram621_run0.bind (run row27686Orientation.signs 19 0x70627681608186b961a960a996b896a561a5a685a974819395739173a6536352987195718571)) = box27686_13_gram621_run32 := by decide +kernel

private theorem box27686_13_gram621_run : box27686_13_gram620_left.bind (run row27686Orientation.signs 51 0x70627681608186b961a960a996b896a561a5a685a974819395739173a65363529871957185719541973190318621918061a59174a983978385738273527381738073a653635287a198715371973191809174978352738173a07387a175a1a471a37153717031) = box27686_13_gram621_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x70627681608186b961a960a996b896a561a5a685a974819395739173a65363529871957185719541973190318621918061a59174a983978385738273527381738073a653635287a198715371973191809174978352738173a07387a175a1a471a37153717031 box27686_13_gram621_run0_eq (box27686_13_gram621_run32_eq)

def box27686_13_gram621 : Tree 12 := .close 51 0x70627681608186b961a960a996b896a561a5a685a974819395739173a65363529871957185719541973190318621918061a59174a983978385738273527381738073a653635287a198715371973191809174978352738173a07387a175a1a471a37153717031
private theorem box27686_13_gram621_checked : box27686_13_gram621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram620_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram621_run (by decide +kernel)

private def box27686_13_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram620_right.bind (run row27686Orientation.signs 30 0x8261618761758273763287a1321063a8a68585738173a653635287a18571537186212130321061a58273527381732173a653635287a175a1a3715371))).map Grid.toRows)
private def box27686_13_gram622_run0 : Option (Grid 12) := box27686_13_gram622_run0Rows.map Grid.ofRows
private theorem box27686_13_gram622_run0_eq : (box27686_13_gram620_right.bind (run row27686Orientation.signs 30 0x8261618761758273763287a1321063a8a68585738173a653635287a18571537186212130321061a58273527381732173a653635287a175a1a3715371)) = box27686_13_gram622_run0 := by decide +kernel

private theorem box27686_13_gram622_run : box27686_13_gram620_right.bind (run row27686Orientation.signs 30 0x8261618761758273763287a1321063a8a68585738173a653635287a18571537186212130321061a58273527381732173a653635287a175a1a3715371) = box27686_13_gram622_run0 :=
  box27686_13_gram622_run0_eq

def box27686_13_gram622 : Tree 12 := .close 30 0x8261618761758273763287a1321063a8a68585738173a653635287a18571537186212130321061a58273527381732173a653635287a175a1a3715371
private theorem box27686_13_gram622_checked : box27686_13_gram622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram620_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram622_run (by decide +kernel)

def box27686_13_gram620 : Tree 12 := .split 9 0x983063203210527381732173807360727031 1 7 (-32215663721436) box27686_13_gram621 box27686_13_gram622
private theorem box27686_13_gram620_checked : box27686_13_gram620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram618_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram620_run box27686_13_gram620_left_eq box27686_13_gram620_right_eq box27686_13_gram621_checked box27686_13_gram622_checked

def box27686_13_gram618 : Tree 12 := .split 6 0x765387a15371817387a175a1 3 7 (50635630354203) box27686_13_gram619 box27686_13_gram620
private theorem box27686_13_gram618_checked : box27686_13_gram618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram617_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram618_run box27686_13_gram618_left_eq box27686_13_gram618_right_eq box27686_13_gram619_checked box27686_13_gram620_checked

private def box27686_13_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram617_right.bind (run row27686Orientation.signs 7 0x817387a1537187a375a1a471a371))).map Grid.toRows)
private def box27686_13_gram623_run0 : Option (Grid 12) := box27686_13_gram623_run0Rows.map Grid.ofRows
private theorem box27686_13_gram623_run0_eq : (box27686_13_gram617_right.bind (run row27686Orientation.signs 7 0x817387a1537187a375a1a471a371)) = box27686_13_gram623_run0 := by decide +kernel

private theorem box27686_13_gram623_run : box27686_13_gram617_right.bind (run row27686Orientation.signs 7 0x817387a1537187a375a1a471a371) = box27686_13_gram623_run0 :=
  box27686_13_gram623_run0_eq

private def box27686_13_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram623_run0 0 0 3 7 (50635630354203) false).map Grid.toRows)
private def box27686_13_gram623_left : Option (Grid 12) := box27686_13_gram623_leftRows.map Grid.ofRows
private theorem box27686_13_gram623_left_eq : splitChild? row27686Orientation.signs box27686_13_gram623_run0 0 0 3 7 (50635630354203) false = box27686_13_gram623_left := by decide +kernel

private def box27686_13_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram623_run0 0 0 3 7 (50635630354203) true).map Grid.toRows)
private def box27686_13_gram623_right : Option (Grid 12) := box27686_13_gram623_rightRows.map Grid.ofRows
private theorem box27686_13_gram623_right_eq : splitChild? row27686Orientation.signs box27686_13_gram623_run0 0 0 3 7 (50635630354203) true = box27686_13_gram623_right := by decide +kernel

private def box27686_13_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram623_left.bind (run row27686Orientation.signs 32 0x76326341763164909640321096b863b843a7b3a6ba8661a5a382607264a1a68176818261a6218621984063a884a761a56473a273827381738073a3828732703287a176818471647182614031a62143a761a5a27382738173a382873287a18261a62186217621632161a5a2738173a382873287a18261a62186212130321061a5a2738273817387a1a6212130321061a5a273817387a1a62121303210a27381732173615287a12130321052738173217387a1a37153717031))).map Grid.toRows)
private def box27686_13_gram624_run0 : Option (Grid 12) := box27686_13_gram624_run0Rows.map Grid.ofRows
private theorem box27686_13_gram624_run0_eq : (box27686_13_gram623_left.bind (run row27686Orientation.signs 32 0x76326341763164909640321096b863b843a7b3a6ba8661a5a382607264a1a68176818261a6218621984063a884a761a56473a273827381738073a3828732703287a176818471647182614031a62143a761a5a27382738173a382873287a18261a62186217621632161a5a2738173a382873287a18261a62186212130321061a5a2738273817387a1a6212130321061a5a273817387a1a62121303210a27381732173615287a12130321052738173217387a1a37153717031)) = box27686_13_gram624_run0 := by decide +kernel

private def box27686_13_gram624_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram624_run0.bind (run row27686Orientation.signs 32 0x76326341763164909640321096b863b843a7b3a6ba8661a5a382607264a1a68176818261a6218621984063a884a761a56473a273827381738073a3828732703287a176818471647182614031a62143a761a5a27382738173a382873287a18261a62186217621632161a5a2738173a382873287a18261a621))).map Grid.toRows)
private def box27686_13_gram624_run32 : Option (Grid 12) := box27686_13_gram624_run32Rows.map Grid.ofRows
private theorem box27686_13_gram624_run32_eq : (box27686_13_gram624_run0.bind (run row27686Orientation.signs 32 0x76326341763164909640321096b863b843a7b3a6ba8661a5a382607264a1a68176818261a6218621984063a884a761a56473a273827381738073a3828732703287a176818471647182614031a62143a761a5a27382738173a382873287a18261a62186217621632161a5a2738173a382873287a18261a621)) = box27686_13_gram624_run32 := by decide +kernel

private def box27686_13_gram624_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram624_run32.bind (run row27686Orientation.signs 28 0x76326341763164909640321096b863b843a7b3a6ba8661a5a382607264a1a68176818261a6218621984063a884a761a56473a27382738173))).map Grid.toRows)
private def box27686_13_gram624_run64 : Option (Grid 12) := box27686_13_gram624_run64Rows.map Grid.ofRows
private theorem box27686_13_gram624_run64_eq : (box27686_13_gram624_run32.bind (run row27686Orientation.signs 28 0x76326341763164909640321096b863b843a7b3a6ba8661a5a382607264a1a68176818261a6218621984063a884a761a56473a27382738173)) = box27686_13_gram624_run64 := by decide +kernel

private theorem box27686_13_gram624_run : box27686_13_gram623_left.bind (run row27686Orientation.signs 92 0x76326341763164909640321096b863b843a7b3a6ba8661a5a382607264a1a68176818261a6218621984063a884a761a56473a273827381738073a3828732703287a176818471647182614031a62143a761a5a27382738173a382873287a18261a62186217621632161a5a2738173a382873287a18261a62186212130321061a5a2738273817387a1a6212130321061a5a273817387a1a62121303210a27381732173615287a12130321052738173217387a1a37153717031) = box27686_13_gram624_run64 :=
  run_from_eq row27686Orientation.signs 32 60 0x76326341763164909640321096b863b843a7b3a6ba8661a5a382607264a1a68176818261a6218621984063a884a761a56473a273827381738073a3828732703287a176818471647182614031a62143a761a5a27382738173a382873287a18261a62186217621632161a5a2738173a382873287a18261a62186212130321061a5a2738273817387a1a6212130321061a5a273817387a1a62121303210a27381732173615287a12130321052738173217387a1a37153717031 box27686_13_gram624_run0_eq (run_from_eq row27686Orientation.signs 32 28 0x76326341763164909640321096b863b843a7b3a6ba8661a5a382607264a1a68176818261a6218621984063a884a761a56473a273827381738073a3828732703287a176818471647182614031a62143a761a5a27382738173a382873287a18261a62186217621632161a5a2738173a382873287a18261a621 box27686_13_gram624_run32_eq (box27686_13_gram624_run64_eq))

def box27686_13_gram624 : Tree 12 := .close 92 0x76326341763164909640321096b863b843a7b3a6ba8661a5a382607264a1a68176818261a6218621984063a884a761a56473a273827381738073a3828732703287a176818471647182614031a62143a761a5a27382738173a382873287a18261a62186217621632161a5a2738173a382873287a18261a62186212130321061a5a2738273817387a1a6212130321061a5a273817387a1a62121303210a27381732173615287a12130321052738173217387a1a37153717031
private theorem box27686_13_gram624_checked : box27686_13_gram624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram623_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram624_run (by decide +kernel)

private def box27686_13_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram623_right.bind (run row27686Orientation.signs 25 0x61a5817387a1a62161a58173765387a1a6212130321061a5a62161a5a2738173a653635287a121303210527381732173a371))).map Grid.toRows)
private def box27686_13_gram625_run0 : Option (Grid 12) := box27686_13_gram625_run0Rows.map Grid.ofRows
private theorem box27686_13_gram625_run0_eq : (box27686_13_gram623_right.bind (run row27686Orientation.signs 25 0x61a5817387a1a62161a58173765387a1a6212130321061a5a62161a5a2738173a653635287a121303210527381732173a371)) = box27686_13_gram625_run0 := by decide +kernel

private theorem box27686_13_gram625_run : box27686_13_gram623_right.bind (run row27686Orientation.signs 25 0x61a5817387a1a62161a58173765387a1a6212130321061a5a62161a5a2738173a653635287a121303210527381732173a371) = box27686_13_gram625_run0 :=
  box27686_13_gram625_run0_eq

private def box27686_13_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram625_run0 0 0 1 7 (-32215663721436) false).map Grid.toRows)
private def box27686_13_gram625_left : Option (Grid 12) := box27686_13_gram625_leftRows.map Grid.ofRows
private theorem box27686_13_gram625_left_eq : splitChild? row27686Orientation.signs box27686_13_gram625_run0 0 0 1 7 (-32215663721436) false = box27686_13_gram625_left := by decide +kernel

private def box27686_13_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram625_run0 0 0 1 7 (-32215663721436) true).map Grid.toRows)
private def box27686_13_gram625_right : Option (Grid 12) := box27686_13_gram625_rightRows.map Grid.ofRows
private theorem box27686_13_gram625_right_eq : splitChild? row27686Orientation.signs box27686_13_gram625_run0 0 0 1 7 (-32215663721436) true = box27686_13_gram625_right := by decide +kernel

private def box27686_13_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram625_left.bind (run row27686Orientation.signs 27 0x409898b684a196718671973196b8617597838473914387a18671437140317621984084a743a761758173807387a175a1a47170317621))).map Grid.toRows)
private def box27686_13_gram626_run0 : Option (Grid 12) := box27686_13_gram626_run0Rows.map Grid.ofRows
private theorem box27686_13_gram626_run0_eq : (box27686_13_gram625_left.bind (run row27686Orientation.signs 27 0x409898b684a196718671973196b8617597838473914387a18671437140317621984084a743a761758173807387a175a1a47170317621)) = box27686_13_gram626_run0 := by decide +kernel

private theorem box27686_13_gram626_run : box27686_13_gram625_left.bind (run row27686Orientation.signs 27 0x409898b684a196718671973196b8617597838473914387a18671437140317621984084a743a761758173807387a175a1a47170317621) = box27686_13_gram626_run0 :=
  box27686_13_gram626_run0_eq

def box27686_13_gram626 : Tree 12 := .close 27 0x409898b684a196718671973196b8617597838473914387a18671437140317621984084a743a761758173807387a175a1a47170317621
private theorem box27686_13_gram626_checked : box27686_13_gram626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram625_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram626_run (by decide +kernel)

private def box27686_13_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram625_right.bind (run row27686Orientation.signs 32 0x8176617575a3768381738763a3826372763287a17681637182612130321063a8a68561758573a2738173a382873287a1a6718671537182617621213032106175a27382738173217387a175a18671a3717621))).map Grid.toRows)
private def box27686_13_gram627_run0 : Option (Grid 12) := box27686_13_gram627_run0Rows.map Grid.ofRows
private theorem box27686_13_gram627_run0_eq : (box27686_13_gram625_right.bind (run row27686Orientation.signs 32 0x8176617575a3768381738763a3826372763287a17681637182612130321063a8a68561758573a2738173a382873287a1a6718671537182617621213032106175a27382738173217387a175a18671a3717621)) = box27686_13_gram627_run0 := by decide +kernel

private def box27686_13_gram627_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram627_run0.bind (run row27686Orientation.signs 9 0x8176617575a3768381738763a38263727632))).map Grid.toRows)
private def box27686_13_gram627_run32 : Option (Grid 12) := box27686_13_gram627_run32Rows.map Grid.ofRows
private theorem box27686_13_gram627_run32_eq : (box27686_13_gram627_run0.bind (run row27686Orientation.signs 9 0x8176617575a3768381738763a38263727632)) = box27686_13_gram627_run32 := by decide +kernel

private theorem box27686_13_gram627_run : box27686_13_gram625_right.bind (run row27686Orientation.signs 41 0x8176617575a3768381738763a3826372763287a17681637182612130321063a8a68561758573a2738173a382873287a1a6718671537182617621213032106175a27382738173217387a175a18671a3717621) = box27686_13_gram627_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x8176617575a3768381738763a3826372763287a17681637182612130321063a8a68561758573a2738173a382873287a1a6718671537182617621213032106175a27382738173217387a175a18671a3717621 box27686_13_gram627_run0_eq (box27686_13_gram627_run32_eq)

def box27686_13_gram627 : Tree 12 := .close 41 0x8176617575a3768381738763a3826372763287a17681637182612130321063a8a68561758573a2738173a382873287a1a6718671537182617621213032106175a27382738173217387a175a18671a3717621
private theorem box27686_13_gram627_checked : box27686_13_gram627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram625_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram627_run (by decide +kernel)

def box27686_13_gram625 : Tree 12 := .split 25 0x61a5817387a1a62161a58173765387a1a6212130321061a5a62161a5a2738173a653635287a121303210527381732173a371 1 7 (-32215663721436) box27686_13_gram626 box27686_13_gram627
private theorem box27686_13_gram625_checked : box27686_13_gram625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram623_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram625_run box27686_13_gram625_left_eq box27686_13_gram625_right_eq box27686_13_gram626_checked box27686_13_gram627_checked

def box27686_13_gram623 : Tree 12 := .split 7 0x817387a1537187a375a1a471a371 3 7 (50635630354203) box27686_13_gram624 box27686_13_gram625
private theorem box27686_13_gram623_checked : box27686_13_gram623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram617_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram623_run box27686_13_gram623_left_eq box27686_13_gram623_right_eq box27686_13_gram624_checked box27686_13_gram625_checked

def box27686_13_gram617 : Tree 12 := .split 15 0x213032106372213032102173213032102173213032102173213032102173 1 10 (90268420643304) box27686_13_gram618 box27686_13_gram623
private theorem box27686_13_gram617_checked : box27686_13_gram617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram607_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram617_run box27686_13_gram617_left_eq box27686_13_gram617_right_eq box27686_13_gram618_checked box27686_13_gram623_checked

def box27686_13_gram607 : Tree 12 := .split 0 0x0 1 7 (-43826215105810) box27686_13_gram608 box27686_13_gram617
theorem box27686_13_gram607_checked : box27686_13_gram607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram593_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram607_run box27686_13_gram607_left_eq box27686_13_gram607_right_eq box27686_13_gram608_checked box27686_13_gram617_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
