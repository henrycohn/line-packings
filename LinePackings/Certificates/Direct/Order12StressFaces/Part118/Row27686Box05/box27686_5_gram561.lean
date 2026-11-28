module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_5_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram560_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_5_gram561_run0 : Option (Grid 12) := box27686_5_gram561_run0Rows.map Grid.ofRows
private theorem box27686_5_gram561_run0_eq : (box27686_5_gram560_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_5_gram561_run0 := by decide +kernel

private theorem box27686_5_gram561_run : box27686_5_gram560_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_5_gram561_run0 :=
  box27686_5_gram561_run0_eq

private def box27686_5_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram561_run0 0 0 3 7 (96085928685271) false).map Grid.toRows)
private def box27686_5_gram561_left : Option (Grid 12) := box27686_5_gram561_leftRows.map Grid.ofRows
private theorem box27686_5_gram561_left_eq : splitChild? row27686Orientation.signs box27686_5_gram561_run0 0 0 3 7 (96085928685271) false = box27686_5_gram561_left := by decide +kernel

private def box27686_5_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram561_run0 0 0 3 7 (96085928685271) true).map Grid.toRows)
private def box27686_5_gram561_right : Option (Grid 12) := box27686_5_gram561_rightRows.map Grid.ofRows
private theorem box27686_5_gram561_right_eq : splitChild? row27686Orientation.signs box27686_5_gram561_run0 0 0 3 7 (96085928685271) true = box27686_5_gram561_right := by decide +kernel

private def box27686_5_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram561_left.bind (run row27686Orientation.signs 7 0x92309783a2733270983080737031))).map Grid.toRows)
private def box27686_5_gram562_run0 : Option (Grid 12) := box27686_5_gram562_run0Rows.map Grid.ofRows
private theorem box27686_5_gram562_run0_eq : (box27686_5_gram561_left.bind (run row27686Orientation.signs 7 0x92309783a2733270983080737031)) = box27686_5_gram562_run0 := by decide +kernel

private theorem box27686_5_gram562_run : box27686_5_gram561_left.bind (run row27686Orientation.signs 7 0x92309783a2733270983080737031) = box27686_5_gram562_run0 :=
  box27686_5_gram562_run0_eq

private def box27686_5_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram562_run0 0 0 1 7 (-28078501083034) false).map Grid.toRows)
private def box27686_5_gram562_left : Option (Grid 12) := box27686_5_gram562_leftRows.map Grid.ofRows
private theorem box27686_5_gram562_left_eq : splitChild? row27686Orientation.signs box27686_5_gram562_run0 0 0 1 7 (-28078501083034) false = box27686_5_gram562_left := by decide +kernel

private def box27686_5_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram562_run0 0 0 1 7 (-28078501083034) true).map Grid.toRows)
private def box27686_5_gram562_right : Option (Grid 12) := box27686_5_gram562_rightRows.map Grid.ofRows
private theorem box27686_5_gram562_right_eq : splitChild? row27686Orientation.signs box27686_5_gram562_run0 0 0 1 7 (-28078501083034) true = box27686_5_gram562_right := by decide +kernel

private def box27686_5_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram562_left.bind (run row27686Orientation.signs 32 0x819481939183817387a1987184717194917481939783918391738173984387a1874191748493819397838173914387a184a198714371973184a08490918043a791748173a07387a1a471a3717031))).map Grid.toRows)
private def box27686_5_gram563_run0 : Option (Grid 12) := box27686_5_gram563_run0Rows.map Grid.ofRows
private theorem box27686_5_gram563_run0_eq : (box27686_5_gram562_left.bind (run row27686Orientation.signs 32 0x819481939183817387a1987184717194917481939783918391738173984387a1874191748493819397838173914387a184a198714371973184a08490918043a791748173a07387a1a471a3717031)) = box27686_5_gram563_run0 := by decide +kernel

private def box27686_5_gram563_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram563_run0.bind (run row27686Orientation.signs 7 0x819481939183817387a198718471))).map Grid.toRows)
private def box27686_5_gram563_run32 : Option (Grid 12) := box27686_5_gram563_run32Rows.map Grid.ofRows
private theorem box27686_5_gram563_run32_eq : (box27686_5_gram563_run0.bind (run row27686Orientation.signs 7 0x819481939183817387a198718471)) = box27686_5_gram563_run32 := by decide +kernel

private theorem box27686_5_gram563_run : box27686_5_gram562_left.bind (run row27686Orientation.signs 39 0x819481939183817387a1987184717194917481939783918391738173984387a1874191748493819397838173914387a184a198714371973184a08490918043a791748173a07387a1a471a3717031) = box27686_5_gram563_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x819481939183817387a1987184717194917481939783918391738173984387a1874191748493819397838173914387a184a198714371973184a08490918043a791748173a07387a1a471a3717031 box27686_5_gram563_run0_eq (box27686_5_gram563_run32_eq)

def box27686_5_gram563 : Tree 12 := .close 39 0x819481939183817387a1987184717194917481939783918391738173984387a1874191748493819397838173914387a184a198714371973184a08490918043a791748173a07387a1a471a3717031
private theorem box27686_5_gram563_checked : box27686_5_gram563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram562_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram563_run (by decide +kernel)

private def box27686_5_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram562_right.bind (run row27686Orientation.signs 8 0x21302173607253717651327075a17031))).map Grid.toRows)
private def box27686_5_gram564_run0 : Option (Grid 12) := box27686_5_gram564_run0Rows.map Grid.ofRows
private theorem box27686_5_gram564_run0_eq : (box27686_5_gram562_right.bind (run row27686Orientation.signs 8 0x21302173607253717651327075a17031)) = box27686_5_gram564_run0 := by decide +kernel

private theorem box27686_5_gram564_run : box27686_5_gram562_right.bind (run row27686Orientation.signs 8 0x21302173607253717651327075a17031) = box27686_5_gram564_run0 :=
  box27686_5_gram564_run0_eq

private def box27686_5_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram564_run0 0 0 1 10 (75229885023374) false).map Grid.toRows)
private def box27686_5_gram564_left : Option (Grid 12) := box27686_5_gram564_leftRows.map Grid.ofRows
private theorem box27686_5_gram564_left_eq : splitChild? row27686Orientation.signs box27686_5_gram564_run0 0 0 1 10 (75229885023374) false = box27686_5_gram564_left := by decide +kernel

private def box27686_5_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram564_run0 0 0 1 10 (75229885023374) true).map Grid.toRows)
private def box27686_5_gram564_right : Option (Grid 12) := box27686_5_gram564_rightRows.map Grid.ofRows
private theorem box27686_5_gram564_right_eq : splitChild? row27686Orientation.signs box27686_5_gram564_run0 0 0 1 10 (75229885023374) true = box27686_5_gram564_right := by decide +kernel

private def box27686_5_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram564_left.bind (run row27686Orientation.signs 32 0x7062768160816175763263a886a561a5a68585738173a6537653635287a185718640632064a5a6858573527381738073607287a184a18571547153716451405184a781735073765387a175a154a1a471a3716320))).map Grid.toRows)
private def box27686_5_gram565_run0 : Option (Grid 12) := box27686_5_gram565_run0Rows.map Grid.ofRows
private theorem box27686_5_gram565_run0_eq : (box27686_5_gram564_left.bind (run row27686Orientation.signs 32 0x7062768160816175763263a886a561a5a68585738173a6537653635287a185718640632064a5a6858573527381738073607287a184a18571547153716451405184a781735073765387a175a154a1a471a3716320)) = box27686_5_gram565_run0 := by decide +kernel

private def box27686_5_gram565_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram565_run0.bind (run row27686Orientation.signs 10 0x7062768160816175763263a886a561a5a6858573))).map Grid.toRows)
private def box27686_5_gram565_run32 : Option (Grid 12) := box27686_5_gram565_run32Rows.map Grid.ofRows
private theorem box27686_5_gram565_run32_eq : (box27686_5_gram565_run0.bind (run row27686Orientation.signs 10 0x7062768160816175763263a886a561a5a6858573)) = box27686_5_gram565_run32 := by decide +kernel

private theorem box27686_5_gram565_run : box27686_5_gram564_left.bind (run row27686Orientation.signs 42 0x7062768160816175763263a886a561a5a68585738173a6537653635287a185718640632064a5a6858573527381738073607287a184a18571547153716451405184a781735073765387a175a154a1a471a3716320) = box27686_5_gram565_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x7062768160816175763263a886a561a5a68585738173a6537653635287a185718640632064a5a6858573527381738073607287a184a18571547153716451405184a781735073765387a175a154a1a471a3716320 box27686_5_gram565_run0_eq (box27686_5_gram565_run32_eq)

def box27686_5_gram565 : Tree 12 := .close 42 0x7062768160816175763263a886a561a5a68585738173a6537653635287a185718640632064a5a6858573527381738073607287a184a18571547153716451405184a781735073765387a175a154a1a471a3716320
private theorem box27686_5_gram565_checked : box27686_5_gram565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram564_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram565_run (by decide +kernel)

private def box27686_5_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram564_right.bind (run row27686Orientation.signs 32 0x8064649396838073876364539672637260727062763284a17681608164716371762192a0849096b863a864a5a68586756175a9749783857381738073a671867185717621984061a587a184a1a62184a761a581738073a6537653635287a1632052738173607287a154715371405143a7a9838173a07350737653a07287a175a154a1a471a371a2716320))).map Grid.toRows)
private def box27686_5_gram566_run0 : Option (Grid 12) := box27686_5_gram566_run0Rows.map Grid.ofRows
private theorem box27686_5_gram566_run0_eq : (box27686_5_gram564_right.bind (run row27686Orientation.signs 32 0x8064649396838073876364539672637260727062763284a17681608164716371762192a0849096b863a864a5a68586756175a9749783857381738073a671867185717621984061a587a184a1a62184a761a581738073a6537653635287a1632052738173607287a154715371405143a7a9838173a07350737653a07287a175a154a1a471a371a2716320)) = box27686_5_gram566_run0 := by decide +kernel

private def box27686_5_gram566_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram566_run0.bind (run row27686Orientation.signs 32 0x8064649396838073876364539672637260727062763284a17681608164716371762192a0849096b863a864a5a68586756175a9749783857381738073a671867185717621984061a587a1))).map Grid.toRows)
private def box27686_5_gram566_run32 : Option (Grid 12) := box27686_5_gram566_run32Rows.map Grid.ofRows
private theorem box27686_5_gram566_run32_eq : (box27686_5_gram566_run0.bind (run row27686Orientation.signs 32 0x8064649396838073876364539672637260727062763284a17681608164716371762192a0849096b863a864a5a68586756175a9749783857381738073a671867185717621984061a587a1)) = box27686_5_gram566_run32 := by decide +kernel

private def box27686_5_gram566_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram566_run32.bind (run row27686Orientation.signs 5 0x80646493968380738763))).map Grid.toRows)
private def box27686_5_gram566_run64 : Option (Grid 12) := box27686_5_gram566_run64Rows.map Grid.ofRows
private theorem box27686_5_gram566_run64_eq : (box27686_5_gram566_run32.bind (run row27686Orientation.signs 5 0x80646493968380738763)) = box27686_5_gram566_run64 := by decide +kernel

private theorem box27686_5_gram566_run : box27686_5_gram564_right.bind (run row27686Orientation.signs 69 0x8064649396838073876364539672637260727062763284a17681608164716371762192a0849096b863a864a5a68586756175a9749783857381738073a671867185717621984061a587a184a1a62184a761a581738073a6537653635287a1632052738173607287a154715371405143a7a9838173a07350737653a07287a175a154a1a471a371a2716320) = box27686_5_gram566_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x8064649396838073876364539672637260727062763284a17681608164716371762192a0849096b863a864a5a68586756175a9749783857381738073a671867185717621984061a587a184a1a62184a761a581738073a6537653635287a1632052738173607287a154715371405143a7a9838173a07350737653a07287a175a154a1a471a371a2716320 box27686_5_gram566_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x8064649396838073876364539672637260727062763284a17681608164716371762192a0849096b863a864a5a68586756175a9749783857381738073a671867185717621984061a587a1 box27686_5_gram566_run32_eq (box27686_5_gram566_run64_eq))

def box27686_5_gram566 : Tree 12 := .close 69 0x8064649396838073876364539672637260727062763284a17681608164716371762192a0849096b863a864a5a68586756175a9749783857381738073a671867185717621984061a587a184a1a62184a761a581738073a6537653635287a1632052738173607287a154715371405143a7a9838173a07350737653a07287a175a154a1a471a371a2716320
private theorem box27686_5_gram566_checked : box27686_5_gram566.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram564_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram566_run (by decide +kernel)

def box27686_5_gram564 : Tree 12 := .split 8 0x21302173607253717651327075a17031 1 10 (75229885023374) box27686_5_gram565 box27686_5_gram566
private theorem box27686_5_gram564_checked : box27686_5_gram564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram562_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram564_run box27686_5_gram564_left_eq box27686_5_gram564_right_eq box27686_5_gram565_checked box27686_5_gram566_checked

def box27686_5_gram562 : Tree 12 := .split 7 0x92309783a2733270983080737031 1 7 (-28078501083034) box27686_5_gram563 box27686_5_gram564
private theorem box27686_5_gram562_checked : box27686_5_gram562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram561_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram562_run box27686_5_gram562_left_eq box27686_5_gram562_right_eq box27686_5_gram563_checked box27686_5_gram564_checked

private def box27686_5_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram561_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_5_gram567_run0 : Option (Grid 12) := box27686_5_gram567_run0Rows.map Grid.ofRows
private theorem box27686_5_gram567_run0_eq : (box27686_5_gram561_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_5_gram567_run0 := by decide +kernel

private theorem box27686_5_gram567_run : box27686_5_gram561_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_5_gram567_run0 :=
  box27686_5_gram567_run0_eq

private def box27686_5_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram567_run0 0 0 1 7 (-28078501083034) false).map Grid.toRows)
private def box27686_5_gram567_left : Option (Grid 12) := box27686_5_gram567_leftRows.map Grid.ofRows
private theorem box27686_5_gram567_left_eq : splitChild? row27686Orientation.signs box27686_5_gram567_run0 0 0 1 7 (-28078501083034) false = box27686_5_gram567_left := by decide +kernel

private def box27686_5_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram567_run0 0 0 1 7 (-28078501083034) true).map Grid.toRows)
private def box27686_5_gram567_right : Option (Grid 12) := box27686_5_gram567_rightRows.map Grid.ofRows
private theorem box27686_5_gram567_right_eq : splitChild? row27686Orientation.signs box27686_5_gram567_run0 0 0 1 7 (-28078501083034) true = box27686_5_gram567_right := by decide +kernel

private def box27686_5_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram567_left.bind (run row27686Orientation.signs 32 0x8174817387a1849098408193807387a140818471874190319174849381939783918381739843914387a184a1437184a08490983084a743a7a0738073a471a3717031))).map Grid.toRows)
private def box27686_5_gram568_run0 : Option (Grid 12) := box27686_5_gram568_run0Rows.map Grid.ofRows
private theorem box27686_5_gram568_run0_eq : (box27686_5_gram567_left.bind (run row27686Orientation.signs 32 0x8174817387a1849098408193807387a140818471874190319174849381939783918381739843914387a184a1437184a08490983084a743a7a0738073a471a3717031)) = box27686_5_gram568_run0 := by decide +kernel

private def box27686_5_gram568_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram568_run0.bind (run row27686Orientation.signs 1 0x8174))).map Grid.toRows)
private def box27686_5_gram568_run32 : Option (Grid 12) := box27686_5_gram568_run32Rows.map Grid.ofRows
private theorem box27686_5_gram568_run32_eq : (box27686_5_gram568_run0.bind (run row27686Orientation.signs 1 0x8174)) = box27686_5_gram568_run32 := by decide +kernel

private theorem box27686_5_gram568_run : box27686_5_gram567_left.bind (run row27686Orientation.signs 33 0x8174817387a1849098408193807387a140818471874190319174849381939783918381739843914387a184a1437184a08490983084a743a7a0738073a471a3717031) = box27686_5_gram568_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x8174817387a1849098408193807387a140818471874190319174849381939783918381739843914387a184a1437184a08490983084a743a7a0738073a471a3717031 box27686_5_gram568_run0_eq (box27686_5_gram568_run32_eq)

def box27686_5_gram568 : Tree 12 := .close 33 0x8174817387a1849098408193807387a140818471874190319174849381939783918381739843914387a184a1437184a08490983084a743a7a0738073a471a3717031
private theorem box27686_5_gram568_checked : box27686_5_gram568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram567_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram568_run (by decide +kernel)

private def box27686_5_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram567_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_5_gram569_run0 : Option (Grid 12) := box27686_5_gram569_run0Rows.map Grid.ofRows
private theorem box27686_5_gram569_run0_eq : (box27686_5_gram567_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_5_gram569_run0 := by decide +kernel

private theorem box27686_5_gram569_run : box27686_5_gram567_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_5_gram569_run0 :=
  box27686_5_gram569_run0_eq

private def box27686_5_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram569_run0 0 0 1 10 (75229885023374) false).map Grid.toRows)
private def box27686_5_gram569_left : Option (Grid 12) := box27686_5_gram569_leftRows.map Grid.ofRows
private theorem box27686_5_gram569_left_eq : splitChild? row27686Orientation.signs box27686_5_gram569_run0 0 0 1 10 (75229885023374) false = box27686_5_gram569_left := by decide +kernel

private def box27686_5_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram569_run0 0 0 1 10 (75229885023374) true).map Grid.toRows)
private def box27686_5_gram569_right : Option (Grid 12) := box27686_5_gram569_rightRows.map Grid.ofRows
private theorem box27686_5_gram569_right_eq : splitChild? row27686Orientation.signs box27686_5_gram569_run0 0 0 1 10 (75229885023374) true = box27686_5_gram569_right := by decide +kernel

private def box27686_5_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram569_left.bind (run row27686Orientation.signs 9 0x6072765363206072547184a787a175a1a471))).map Grid.toRows)
private def box27686_5_gram570_run0 : Option (Grid 12) := box27686_5_gram570_run0Rows.map Grid.ofRows
private theorem box27686_5_gram570_run0_eq : (box27686_5_gram569_left.bind (run row27686Orientation.signs 9 0x6072765363206072547184a787a175a1a471)) = box27686_5_gram570_run0 := by decide +kernel

private theorem box27686_5_gram570_run : box27686_5_gram569_left.bind (run row27686Orientation.signs 9 0x6072765363206072547184a787a175a1a471) = box27686_5_gram570_run0 :=
  box27686_5_gram570_run0_eq

private def box27686_5_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram570_run0 0 0 3 7 (102130943250495) false).map Grid.toRows)
private def box27686_5_gram570_left : Option (Grid 12) := box27686_5_gram570_leftRows.map Grid.ofRows
private theorem box27686_5_gram570_left_eq : splitChild? row27686Orientation.signs box27686_5_gram570_run0 0 0 3 7 (102130943250495) false = box27686_5_gram570_left := by decide +kernel

private def box27686_5_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram570_run0 0 0 3 7 (102130943250495) true).map Grid.toRows)
private def box27686_5_gram570_right : Option (Grid 12) := box27686_5_gram570_rightRows.map Grid.ofRows
private theorem box27686_5_gram570_right_eq : splitChild? row27686Orientation.signs box27686_5_gram570_run0 0 0 3 7 (102130943250495) true = box27686_5_gram570_right := by decide +kernel

private def box27686_5_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram570_left.bind (run row27686Orientation.signs 26 0x21868176867561758265867382735263763263a886a561a5a68585732173a653765363528571327063205273a371537170313270))).map Grid.toRows)
private def box27686_5_gram571_run0 : Option (Grid 12) := box27686_5_gram571_run0Rows.map Grid.ofRows
private theorem box27686_5_gram571_run0_eq : (box27686_5_gram570_left.bind (run row27686Orientation.signs 26 0x21868176867561758265867382735263763263a886a561a5a68585732173a653765363528571327063205273a371537170313270)) = box27686_5_gram571_run0 := by decide +kernel

private theorem box27686_5_gram571_run : box27686_5_gram570_left.bind (run row27686Orientation.signs 26 0x21868176867561758265867382735263763263a886a561a5a68585732173a653765363528571327063205273a371537170313270) = box27686_5_gram571_run0 :=
  box27686_5_gram571_run0_eq

def box27686_5_gram571 : Tree 12 := .close 26 0x21868176867561758265867382735263763263a886a561a5a68585732173a653765363528571327063205273a371537170313270
private theorem box27686_5_gram571_checked : box27686_5_gram571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram570_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram571_run (by decide +kernel)

private def box27686_5_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram570_right.bind (run row27686Orientation.signs 32 0x5286857686758265763263a8a685a6537653635285718640632085738273527380736472607287a184a14051503184903270427381738073507376536453a37163715371437170316320))).map Grid.toRows)
private def box27686_5_gram572_run0 : Option (Grid 12) := box27686_5_gram572_run0Rows.map Grid.ofRows
private theorem box27686_5_gram572_run0_eq : (box27686_5_gram570_right.bind (run row27686Orientation.signs 32 0x5286857686758265763263a8a685a6537653635285718640632085738273527380736472607287a184a14051503184903270427381738073507376536453a37163715371437170316320)) = box27686_5_gram572_run0 := by decide +kernel

private def box27686_5_gram572_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram572_run0.bind (run row27686Orientation.signs 5 0x52868576867582657632))).map Grid.toRows)
private def box27686_5_gram572_run32 : Option (Grid 12) := box27686_5_gram572_run32Rows.map Grid.ofRows
private theorem box27686_5_gram572_run32_eq : (box27686_5_gram572_run0.bind (run row27686Orientation.signs 5 0x52868576867582657632)) = box27686_5_gram572_run32 := by decide +kernel

private theorem box27686_5_gram572_run : box27686_5_gram570_right.bind (run row27686Orientation.signs 37 0x5286857686758265763263a8a685a6537653635285718640632085738273527380736472607287a184a14051503184903270427381738073507376536453a37163715371437170316320) = box27686_5_gram572_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x5286857686758265763263a8a685a6537653635285718640632085738273527380736472607287a184a14051503184903270427381738073507376536453a37163715371437170316320 box27686_5_gram572_run0_eq (box27686_5_gram572_run32_eq)

def box27686_5_gram572 : Tree 12 := .close 37 0x5286857686758265763263a8a685a6537653635285718640632085738273527380736472607287a184a14051503184903270427381738073507376536453a37163715371437170316320
private theorem box27686_5_gram572_checked : box27686_5_gram572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram570_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram572_run (by decide +kernel)

def box27686_5_gram570 : Tree 12 := .split 9 0x6072765363206072547184a787a175a1a471 3 7 (102130943250495) box27686_5_gram571 box27686_5_gram572
private theorem box27686_5_gram570_checked : box27686_5_gram570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram569_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram570_run box27686_5_gram570_left_eq box27686_5_gram570_right_eq box27686_5_gram571_checked box27686_5_gram572_checked

private def box27686_5_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram569_right.bind (run row27686Orientation.signs 14 0x76536320607276536320607254715371983084a7807387a175a1a471))).map Grid.toRows)
private def box27686_5_gram573_run0 : Option (Grid 12) := box27686_5_gram573_run0Rows.map Grid.ofRows
private theorem box27686_5_gram573_run0_eq : (box27686_5_gram569_right.bind (run row27686Orientation.signs 14 0x76536320607276536320607254715371983084a7807387a175a1a471)) = box27686_5_gram573_run0 := by decide +kernel

private theorem box27686_5_gram573_run : box27686_5_gram569_right.bind (run row27686Orientation.signs 14 0x76536320607276536320607254715371983084a7807387a175a1a471) = box27686_5_gram573_run0 :=
  box27686_5_gram573_run0_eq

private def box27686_5_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram573_run0 0 0 3 7 (102130943250495) false).map Grid.toRows)
private def box27686_5_gram573_left : Option (Grid 12) := box27686_5_gram573_leftRows.map Grid.ofRows
private theorem box27686_5_gram573_left_eq : splitChild? row27686Orientation.signs box27686_5_gram573_run0 0 0 3 7 (102130943250495) false = box27686_5_gram573_left := by decide +kernel

private def box27686_5_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram573_run0 0 0 3 7 (102130943250495) true).map Grid.toRows)
private def box27686_5_gram573_right : Option (Grid 12) := box27686_5_gram573_rightRows.map Grid.ofRows
private theorem box27686_5_gram573_right_eq : splitChild? row27686Orientation.signs box27686_5_gram573_run0 0 0 3 7 (102130943250495) true = box27686_5_gram573_right := by decide +kernel

private def box27686_5_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram573_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637596729541762192a096b886a561a5a974978385732173a65376539143a072635287a132709830632043a7a983a27352738173a07380736072a371537170313270))).map Grid.toRows)
private def box27686_5_gram574_run0 : Option (Grid 12) := box27686_5_gram574_run0Rows.map Grid.ofRows
private theorem box27686_5_gram574_run0_eq : (box27686_5_gram573_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637596729541762192a096b886a561a5a974978385732173a65376539143a072635287a132709830632043a7a983a27352738173a07380736072a371537170313270)) = box27686_5_gram574_run0 := by decide +kernel

private def box27686_5_gram574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram574_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967586756375))).map Grid.toRows)
private def box27686_5_gram574_run32 : Option (Grid 12) := box27686_5_gram574_run32Rows.map Grid.ofRows
private theorem box27686_5_gram574_run32_eq : (box27686_5_gram574_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967586756375)) = box27686_5_gram574_run32 := by decide +kernel

private theorem box27686_5_gram574_run : box27686_5_gram573_left.bind (run row27686Orientation.signs 39 0x63b996b8b39898b696758675637596729541762192a096b886a561a5a974978385732173a65376539143a072635287a132709830632043a7a983a27352738173a07380736072a371537170313270) = box27686_5_gram574_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b696758675637596729541762192a096b886a561a5a974978385732173a65376539143a072635287a132709830632043a7a983a27352738173a07380736072a371537170313270 box27686_5_gram574_run0_eq (box27686_5_gram574_run32_eq)

def box27686_5_gram574 : Tree 12 := .close 39 0x63b996b8b39898b696758675637596729541762192a096b886a561a5a974978385732173a65376539143a072635287a132709830632043a7a983a27352738173a07380736072a371537170313270
private theorem box27686_5_gram574_checked : box27686_5_gram574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram573_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram574_run (by decide +kernel)

private def box27686_5_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram573_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586756375762161a5a6537653635285719541632060727692967292a096b898408640a97497839183857352738173217380736453914387a184a1a2714051503184a08490327098306320a98381732173a07380735073a0726072a3716371537143717031))).map Grid.toRows)
private def box27686_5_gram575_run0 : Option (Grid 12) := box27686_5_gram575_run0Rows.map Grid.ofRows
private theorem box27686_5_gram575_run0_eq : (box27686_5_gram573_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586756375762161a5a6537653635285719541632060727692967292a096b898408640a97497839183857352738173217380736453914387a184a1a2714051503184a08490327098306320a98381732173a07380735073a0726072a3716371537143717031)) = box27686_5_gram575_run0 := by decide +kernel

private def box27686_5_gram575_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram575_run0.bind (run row27686Orientation.signs 23 0x63b996b8b39898b6967586756375762161a5a6537653635285719541632060727692967292a096b898408640a974))).map Grid.toRows)
private def box27686_5_gram575_run32 : Option (Grid 12) := box27686_5_gram575_run32Rows.map Grid.ofRows
private theorem box27686_5_gram575_run32_eq : (box27686_5_gram575_run0.bind (run row27686Orientation.signs 23 0x63b996b8b39898b6967586756375762161a5a6537653635285719541632060727692967292a096b898408640a974)) = box27686_5_gram575_run32 := by decide +kernel

private theorem box27686_5_gram575_run : box27686_5_gram573_right.bind (run row27686Orientation.signs 55 0x63b996b8b39898b6967586756375762161a5a6537653635285719541632060727692967292a096b898408640a97497839183857352738173217380736453914387a184a1a2714051503184a08490327098306320a98381732173a07380735073a0726072a3716371537143717031) = box27686_5_gram575_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x63b996b8b39898b6967586756375762161a5a6537653635285719541632060727692967292a096b898408640a97497839183857352738173217380736453914387a184a1a2714051503184a08490327098306320a98381732173a07380735073a0726072a3716371537143717031 box27686_5_gram575_run0_eq (box27686_5_gram575_run32_eq)

def box27686_5_gram575 : Tree 12 := .close 55 0x63b996b8b39898b6967586756375762161a5a6537653635285719541632060727692967292a096b898408640a97497839183857352738173217380736453914387a184a1a2714051503184a08490327098306320a98381732173a07380735073a0726072a3716371537143717031
private theorem box27686_5_gram575_checked : box27686_5_gram575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram573_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram575_run (by decide +kernel)

def box27686_5_gram573 : Tree 12 := .split 14 0x76536320607276536320607254715371983084a7807387a175a1a471 3 7 (102130943250495) box27686_5_gram574 box27686_5_gram575
private theorem box27686_5_gram573_checked : box27686_5_gram573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram569_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram573_run box27686_5_gram573_left_eq box27686_5_gram573_right_eq box27686_5_gram574_checked box27686_5_gram575_checked

def box27686_5_gram569 : Tree 12 := .split 2 0x32707031 1 10 (75229885023374) box27686_5_gram570 box27686_5_gram573
private theorem box27686_5_gram569_checked : box27686_5_gram569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram567_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram569_run box27686_5_gram569_left_eq box27686_5_gram569_right_eq box27686_5_gram570_checked box27686_5_gram573_checked

def box27686_5_gram567 : Tree 12 := .split 1 0x9230 1 7 (-28078501083034) box27686_5_gram568 box27686_5_gram569
private theorem box27686_5_gram567_checked : box27686_5_gram567.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram561_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram567_run box27686_5_gram567_left_eq box27686_5_gram567_right_eq box27686_5_gram568_checked box27686_5_gram569_checked

def box27686_5_gram561 : Tree 12 := .split 1 0x87a1 3 7 (96085928685271) box27686_5_gram562 box27686_5_gram567
theorem box27686_5_gram561_checked : box27686_5_gram561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram560_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram561_run box27686_5_gram561_left_eq box27686_5_gram561_right_eq box27686_5_gram562_checked box27686_5_gram567_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
