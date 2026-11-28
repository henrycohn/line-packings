module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box14.Bounds

/-! # Gram checks for row 27516 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27516_14_gram49_run : box27516_14_gram19_right.bind (run row27516Orientation.signs 0 0x0) = box27516_14_gram19_right :=
  run_from_zero row27516Orientation.signs 0 box27516_14_gram19_right

private def box27516_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram19_right 0 0 1 9 (93251511405726) false).map Grid.toRows)
private def box27516_14_gram49_left : Option (Grid 12) := box27516_14_gram49_leftRows.map Grid.ofRows
private theorem box27516_14_gram49_left_eq : splitChild? row27516Orientation.signs box27516_14_gram19_right 0 0 1 9 (93251511405726) false = box27516_14_gram49_left := by decide +kernel

private def box27516_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram19_right 0 0 1 9 (93251511405726) true).map Grid.toRows)
private def box27516_14_gram49_right : Option (Grid 12) := box27516_14_gram49_rightRows.map Grid.ofRows
private theorem box27516_14_gram49_right_eq : splitChild? row27516Orientation.signs box27516_14_gram19_right 0 0 1 9 (93251511405726) true = box27516_14_gram49_right := by decide +kernel

private def box27516_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram49_left.bind (run row27516Orientation.signs 30 0x619591656184819396538691659195616590965063506510531063946094509150616051403196506510609491848493659143915091409196419041))).map Grid.toRows)
private def box27516_14_gram50_run0 : Option (Grid 12) := box27516_14_gram50_run0Rows.map Grid.ofRows
private theorem box27516_14_gram50_run0_eq : (box27516_14_gram49_left.bind (run row27516Orientation.signs 30 0x619591656184819396538691659195616590965063506510531063946094509150616051403196506510609491848493659143915091409196419041)) = box27516_14_gram50_run0 := by decide +kernel

private theorem box27516_14_gram50_run : box27516_14_gram49_left.bind (run row27516Orientation.signs 30 0x619591656184819396538691659195616590965063506510531063946094509150616051403196506510609491848493659143915091409196419041) = box27516_14_gram50_run0 :=
  box27516_14_gram50_run0_eq

def box27516_14_gram50 : Tree 12 := .close 30 0x619591656184819396538691659195616590965063506510531063946094509150616051403196506510609491848493659143915091409196419041
private theorem box27516_14_gram50_checked : box27516_14_gram50.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram49_left = true :=
  Tree.checkToFrom_close_eq box27516_14_gram50_run (by decide +kernel)

private def box27516_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram49_right.bind (run row27516Orientation.signs 3 0x819396b19031))).map Grid.toRows)
private def box27516_14_gram51_run0 : Option (Grid 12) := box27516_14_gram51_run0Rows.map Grid.ofRows
private theorem box27516_14_gram51_run0_eq : (box27516_14_gram49_right.bind (run row27516Orientation.signs 3 0x819396b19031)) = box27516_14_gram51_run0 := by decide +kernel

private theorem box27516_14_gram51_run : box27516_14_gram49_right.bind (run row27516Orientation.signs 3 0x819396b19031) = box27516_14_gram51_run0 :=
  box27516_14_gram51_run0_eq

private def box27516_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram51_run0 0 0 5 9 (-47809012234410) false).map Grid.toRows)
private def box27516_14_gram51_left : Option (Grid 12) := box27516_14_gram51_leftRows.map Grid.ofRows
private theorem box27516_14_gram51_left_eq : splitChild? row27516Orientation.signs box27516_14_gram51_run0 0 0 5 9 (-47809012234410) false = box27516_14_gram51_left := by decide +kernel

private def box27516_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram51_run0 0 0 5 9 (-47809012234410) true).map Grid.toRows)
private def box27516_14_gram51_right : Option (Grid 12) := box27516_14_gram51_rightRows.map Grid.ofRows
private theorem box27516_14_gram51_right_eq : splitChild? row27516Orientation.signs box27516_14_gram51_run0 0 0 5 9 (-47809012234410) true = box27516_14_gram51_right := by decide +kernel

private def box27516_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram51_left.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_14_gram52_run0 : Option (Grid 12) := box27516_14_gram52_run0Rows.map Grid.ofRows
private theorem box27516_14_gram52_run0_eq : (box27516_14_gram51_left.bind (run row27516Orientation.signs 1 0x8593)) = box27516_14_gram52_run0 := by decide +kernel

private theorem box27516_14_gram52_run : box27516_14_gram51_left.bind (run row27516Orientation.signs 1 0x8593) = box27516_14_gram52_run0 :=
  box27516_14_gram52_run0_eq

private def box27516_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram52_run0 0 0 1 9 (111339933914586) false).map Grid.toRows)
private def box27516_14_gram52_left : Option (Grid 12) := box27516_14_gram52_leftRows.map Grid.ofRows
private theorem box27516_14_gram52_left_eq : splitChild? row27516Orientation.signs box27516_14_gram52_run0 0 0 1 9 (111339933914586) false = box27516_14_gram52_left := by decide +kernel

private def box27516_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram52_run0 0 0 1 9 (111339933914586) true).map Grid.toRows)
private def box27516_14_gram52_right : Option (Grid 12) := box27516_14_gram52_rightRows.map Grid.ofRows
private theorem box27516_14_gram52_right_eq : splitChild? row27516Orientation.signs box27516_14_gram52_run0 0 0 1 9 (111339933914586) true = box27516_14_gram52_right := by decide +kernel

private def box27516_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram52_left.bind (run row27516Orientation.signs 32 0x975075a885a787a58593706250618541534175907640612075a86094965485937062769154918741534140315490719071946094819354914391709150919031))).map Grid.toRows)
private def box27516_14_gram53_run0 : Option (Grid 12) := box27516_14_gram53_run0Rows.map Grid.ofRows
private theorem box27516_14_gram53_run0_eq : (box27516_14_gram52_left.bind (run row27516Orientation.signs 32 0x975075a885a787a58593706250618541534175907640612075a86094965485937062769154918741534140315490719071946094819354914391709150919031)) = box27516_14_gram53_run0 := by decide +kernel

private theorem box27516_14_gram53_run : box27516_14_gram52_left.bind (run row27516Orientation.signs 32 0x975075a885a787a58593706250618541534175907640612075a86094965485937062769154918741534140315490719071946094819354914391709150919031) = box27516_14_gram53_run0 :=
  box27516_14_gram53_run0_eq

def box27516_14_gram53 : Tree 12 := .close 32 0x975075a885a787a58593706250618541534175907640612075a86094965485937062769154918741534140315490719071946094819354914391709150919031
private theorem box27516_14_gram53_checked : box27516_14_gram53.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram52_left = true :=
  Tree.checkToFrom_close_eq box27516_14_gram53_run (by decide +kernel)

private def box27516_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram52_right.bind (run row27516Orientation.signs 32 0x539885a787a5859375925361926152619231632121303210529765b39261326196319231632121606310321075a892b652618741602187907190216097407062964160212160764092306120321063946094964160212160612060948091653140316394819396b143919031))).map Grid.toRows)
private def box27516_14_gram54_run0 : Option (Grid 12) := box27516_14_gram54_run0Rows.map Grid.ofRows
private theorem box27516_14_gram54_run0_eq : (box27516_14_gram52_right.bind (run row27516Orientation.signs 32 0x539885a787a5859375925361926152619231632121303210529765b39261326196319231632121606310321075a892b652618741602187907190216097407062964160212160764092306120321063946094964160212160612060948091653140316394819396b143919031)) = box27516_14_gram54_run0 := by decide +kernel

private def box27516_14_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram54_run0.bind (run row27516Orientation.signs 22 0x539885a787a5859375925361926152619231632121303210529765b392613261963192316321216063103210))).map Grid.toRows)
private def box27516_14_gram54_run32 : Option (Grid 12) := box27516_14_gram54_run32Rows.map Grid.ofRows
private theorem box27516_14_gram54_run32_eq : (box27516_14_gram54_run0.bind (run row27516Orientation.signs 22 0x539885a787a5859375925361926152619231632121303210529765b392613261963192316321216063103210)) = box27516_14_gram54_run32 := by decide +kernel

private theorem box27516_14_gram54_run : box27516_14_gram52_right.bind (run row27516Orientation.signs 54 0x539885a787a5859375925361926152619231632121303210529765b39261326196319231632121606310321075a892b652618741602187907190216097407062964160212160764092306120321063946094964160212160612060948091653140316394819396b143919031) = box27516_14_gram54_run32 :=
  run_from_eq row27516Orientation.signs 32 22 0x539885a787a5859375925361926152619231632121303210529765b39261326196319231632121606310321075a892b652618741602187907190216097407062964160212160764092306120321063946094964160212160612060948091653140316394819396b143919031 box27516_14_gram54_run0_eq (box27516_14_gram54_run32_eq)

def box27516_14_gram54 : Tree 12 := .close 54 0x539885a787a5859375925361926152619231632121303210529765b39261326196319231632121606310321075a892b652618741602187907190216097407062964160212160764092306120321063946094964160212160612060948091653140316394819396b143919031
private theorem box27516_14_gram54_checked : box27516_14_gram54.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram52_right = true :=
  Tree.checkToFrom_close_eq box27516_14_gram54_run (by decide +kernel)

def box27516_14_gram52 : Tree 12 := .split 1 0x8593 1 9 (111339933914586) box27516_14_gram53 box27516_14_gram54
private theorem box27516_14_gram52_checked : box27516_14_gram52.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram51_left = true :=
  Tree.checkToFrom_split_eq box27516_14_gram52_run box27516_14_gram52_left_eq box27516_14_gram52_right_eq box27516_14_gram53_checked box27516_14_gram54_checked

private def box27516_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram51_right.bind (run row27516Orientation.signs 11 0xa0b57062b0617640b095609496b4b495549154905091))).map Grid.toRows)
private def box27516_14_gram55_run0 : Option (Grid 12) := box27516_14_gram55_run0Rows.map Grid.ofRows
private theorem box27516_14_gram55_run0_eq : (box27516_14_gram51_right.bind (run row27516Orientation.signs 11 0xa0b57062b0617640b095609496b4b495549154905091)) = box27516_14_gram55_run0 := by decide +kernel

private theorem box27516_14_gram55_run : box27516_14_gram51_right.bind (run row27516Orientation.signs 11 0xa0b57062b0617640b095609496b4b495549154905091) = box27516_14_gram55_run0 :=
  box27516_14_gram55_run0_eq

private def box27516_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram55_run0 0 0 1 9 (111339933914586) false).map Grid.toRows)
private def box27516_14_gram55_left : Option (Grid 12) := box27516_14_gram55_leftRows.map Grid.ofRows
private theorem box27516_14_gram55_left_eq : splitChild? row27516Orientation.signs box27516_14_gram55_run0 0 0 1 9 (111339933914586) false = box27516_14_gram55_left := by decide +kernel

private def box27516_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram55_run0 0 0 1 9 (111339933914586) true).map Grid.toRows)
private def box27516_14_gram55_right : Option (Grid 12) := box27516_14_gram55_rightRows.map Grid.ofRows
private theorem box27516_14_gram55_right_eq : splitChild? row27516Orientation.signs box27516_14_gram55_run0 0 0 1 9 (111339933914586) true = box27516_14_gram55_right := by decide +kernel

private def box27516_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram55_left.bind (run row27516Orientation.signs 6 0x619565946194965465915491))).map Grid.toRows)
private def box27516_14_gram56_run0 : Option (Grid 12) := box27516_14_gram56_run0Rows.map Grid.ofRows
private theorem box27516_14_gram56_run0_eq : (box27516_14_gram55_left.bind (run row27516Orientation.signs 6 0x619565946194965465915491)) = box27516_14_gram56_run0 := by decide +kernel

private theorem box27516_14_gram56_run : box27516_14_gram55_left.bind (run row27516Orientation.signs 6 0x619565946194965465915491) = box27516_14_gram56_run0 :=
  box27516_14_gram56_run0_eq

def box27516_14_gram56 : Tree 12 := .close 6 0x619565946194965465915491
private theorem box27516_14_gram56_checked : box27516_14_gram56.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram55_left = true :=
  Tree.checkToFrom_close_eq box27516_14_gram56_run (by decide +kernel)

private def box27516_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram55_right.bind (run row27516Orientation.signs 18 0x80a7a09787a5a095a9858593706253418790759076406094549143918091509140919031))).map Grid.toRows)
private def box27516_14_gram57_run0 : Option (Grid 12) := box27516_14_gram57_run0Rows.map Grid.ofRows
private theorem box27516_14_gram57_run0_eq : (box27516_14_gram55_right.bind (run row27516Orientation.signs 18 0x80a7a09787a5a095a9858593706253418790759076406094549143918091509140919031)) = box27516_14_gram57_run0 := by decide +kernel

private theorem box27516_14_gram57_run : box27516_14_gram55_right.bind (run row27516Orientation.signs 18 0x80a7a09787a5a095a9858593706253418790759076406094549143918091509140919031) = box27516_14_gram57_run0 :=
  box27516_14_gram57_run0_eq

def box27516_14_gram57 : Tree 12 := .close 18 0x80a7a09787a5a095a9858593706253418790759076406094549143918091509140919031
private theorem box27516_14_gram57_checked : box27516_14_gram57.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram55_right = true :=
  Tree.checkToFrom_close_eq box27516_14_gram57_run (by decide +kernel)

def box27516_14_gram55 : Tree 12 := .split 11 0xa0b57062b0617640b095609496b4b495549154905091 1 9 (111339933914586) box27516_14_gram56 box27516_14_gram57
private theorem box27516_14_gram55_checked : box27516_14_gram55.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram51_right = true :=
  Tree.checkToFrom_split_eq box27516_14_gram55_run box27516_14_gram55_left_eq box27516_14_gram55_right_eq box27516_14_gram56_checked box27516_14_gram57_checked

def box27516_14_gram51 : Tree 12 := .split 3 0x819396b19031 5 9 (-47809012234410) box27516_14_gram52 box27516_14_gram55
private theorem box27516_14_gram51_checked : box27516_14_gram51.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram49_right = true :=
  Tree.checkToFrom_split_eq box27516_14_gram51_run box27516_14_gram51_left_eq box27516_14_gram51_right_eq box27516_14_gram52_checked box27516_14_gram55_checked

def box27516_14_gram49 : Tree 12 := .split 0 0x0 1 9 (93251511405726) box27516_14_gram50 box27516_14_gram51
theorem box27516_14_gram49_checked : box27516_14_gram49.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box27516_14_gram49_run box27516_14_gram49_left_eq box27516_14_gram49_right_eq box27516_14_gram50_checked box27516_14_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
