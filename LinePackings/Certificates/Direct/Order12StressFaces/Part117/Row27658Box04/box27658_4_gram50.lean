module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box04.Bounds

/-! # Gram checks for row 27658 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram30_right.bind (run row27658Orientation.signs 5 0xb083b384435080715071))).map Grid.toRows)
private def box27658_4_gram50_run0 : Option (Grid 12) := box27658_4_gram50_run0Rows.map Grid.ofRows
private theorem box27658_4_gram50_run0_eq : (box27658_4_gram30_right.bind (run row27658Orientation.signs 5 0xb083b384435080715071)) = box27658_4_gram50_run0 := by decide +kernel

private theorem box27658_4_gram50_run : box27658_4_gram30_right.bind (run row27658Orientation.signs 5 0xb083b384435080715071) = box27658_4_gram50_run0 :=
  box27658_4_gram50_run0_eq

private def box27658_4_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram50_run0 0 0 1 7 (-115490134553971) false).map Grid.toRows)
private def box27658_4_gram50_left : Option (Grid 12) := box27658_4_gram50_leftRows.map Grid.ofRows
private theorem box27658_4_gram50_left_eq : splitChild? row27658Orientation.signs box27658_4_gram50_run0 0 0 1 7 (-115490134553971) false = box27658_4_gram50_left := by decide +kernel

private def box27658_4_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram50_run0 0 0 1 7 (-115490134553971) true).map Grid.toRows)
private def box27658_4_gram50_right : Option (Grid 12) := box27658_4_gram50_rightRows.map Grid.ofRows
private theorem box27658_4_gram50_right_eq : splitChild? row27658Orientation.signs box27658_4_gram50_run0 0 0 1 7 (-115490134553971) true = box27658_4_gram50_right := by decide +kernel

private def box27658_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram50_left.bind (run row27658Orientation.signs 32 0xa532a26153413270217071307310a3b9a9b6b376b6a5a165b793b5939573657352736173217376325471534170313270954071307310b3845471437170317310))).map Grid.toRows)
private def box27658_4_gram51_run0 : Option (Grid 12) := box27658_4_gram51_run0Rows.map Grid.ofRows
private theorem box27658_4_gram51_run0_eq : (box27658_4_gram50_left.bind (run row27658Orientation.signs 32 0xa532a26153413270217071307310a3b9a9b6b376b6a5a165b793b5939573657352736173217376325471534170313270954071307310b3845471437170317310)) = box27658_4_gram51_run0 := by decide +kernel

private theorem box27658_4_gram51_run : box27658_4_gram50_left.bind (run row27658Orientation.signs 32 0xa532a26153413270217071307310a3b9a9b6b376b6a5a165b793b5939573657352736173217376325471534170313270954071307310b3845471437170317310) = box27658_4_gram51_run0 :=
  box27658_4_gram51_run0_eq

def box27658_4_gram51 : Tree 12 := .close 32 0xa532a26153413270217071307310a3b9a9b6b376b6a5a165b793b5939573657352736173217376325471534170313270954071307310b3845471437170317310
private theorem box27658_4_gram51_checked : box27658_4_gram51.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram50_left = true :=
  Tree.checkToFrom_close_eq box27658_4_gram51_run (by decide +kernel)

private def box27658_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram50_right.bind (run row27658Orientation.signs 20 0x9540b38490535341435095409053504140314350b540954085415341504140314350547143715071))).map Grid.toRows)
private def box27658_4_gram52_run0 : Option (Grid 12) := box27658_4_gram52_run0Rows.map Grid.ofRows
private theorem box27658_4_gram52_run0_eq : (box27658_4_gram50_right.bind (run row27658Orientation.signs 20 0x9540b38490535341435095409053504140314350b540954085415341504140314350547143715071)) = box27658_4_gram52_run0 := by decide +kernel

private theorem box27658_4_gram52_run : box27658_4_gram50_right.bind (run row27658Orientation.signs 20 0x9540b38490535341435095409053504140314350b540954085415341504140314350547143715071) = box27658_4_gram52_run0 :=
  box27658_4_gram52_run0_eq

private def box27658_4_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram52_run0 0 0 0 7 (100036868628963) false).map Grid.toRows)
private def box27658_4_gram52_left : Option (Grid 12) := box27658_4_gram52_leftRows.map Grid.ofRows
private theorem box27658_4_gram52_left_eq : splitChild? row27658Orientation.signs box27658_4_gram52_run0 0 0 0 7 (100036868628963) false = box27658_4_gram52_left := by decide +kernel

private def box27658_4_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram52_run0 0 0 0 7 (100036868628963) true).map Grid.toRows)
private def box27658_4_gram52_right : Option (Grid 12) := box27658_4_gram52_rightRows.map Grid.ofRows
private theorem box27658_4_gram52_right_eq : splitChild? row27658Orientation.signs box27658_4_gram52_run0 0 0 0 7 (100036868628963) true = box27658_4_gram52_right := by decide +kernel

private def box27658_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram52_left.bind (run row27658Orientation.signs 19 0x954065bab593905395405073905353414031b384617321736152763265324371827032707310))).map Grid.toRows)
private def box27658_4_gram53_run0 : Option (Grid 12) := box27658_4_gram53_run0Rows.map Grid.ofRows
private theorem box27658_4_gram53_run0_eq : (box27658_4_gram52_left.bind (run row27658Orientation.signs 19 0x954065bab593905395405073905353414031b384617321736152763265324371827032707310)) = box27658_4_gram53_run0 := by decide +kernel

private theorem box27658_4_gram53_run : box27658_4_gram52_left.bind (run row27658Orientation.signs 19 0x954065bab593905395405073905353414031b384617321736152763265324371827032707310) = box27658_4_gram53_run0 :=
  box27658_4_gram53_run0_eq

private def box27658_4_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram53_run0 0 0 1 7 (-109591122317611) false).map Grid.toRows)
private def box27658_4_gram53_left : Option (Grid 12) := box27658_4_gram53_leftRows.map Grid.ofRows
private theorem box27658_4_gram53_left_eq : splitChild? row27658Orientation.signs box27658_4_gram53_run0 0 0 1 7 (-109591122317611) false = box27658_4_gram53_left := by decide +kernel

private def box27658_4_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram53_run0 0 0 1 7 (-109591122317611) true).map Grid.toRows)
private def box27658_4_gram53_right : Option (Grid 12) := box27658_4_gram53_rightRows.map Grid.ofRows
private theorem box27658_4_gram53_right_eq : splitChild? row27658Orientation.signs box27658_4_gram53_run0 0 0 1 7 (-109591122317611) true = box27658_4_gram53_right := by decide +kernel

private def box27658_4_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram53_left.bind (run row27658Orientation.signs 32 0x716565a3a352a321a3b9a9b6a296b6a5a165b5936573527392536132a3515341954065baa9b6b6a5a165b384b593657352736173217350739053763254714371507140715341437032707310))).map Grid.toRows)
private def box27658_4_gram54_run0 : Option (Grid 12) := box27658_4_gram54_run0Rows.map Grid.ofRows
private theorem box27658_4_gram54_run0_eq : (box27658_4_gram53_left.bind (run row27658Orientation.signs 32 0x716565a3a352a321a3b9a9b6a296b6a5a165b5936573527392536132a3515341954065baa9b6b6a5a165b384b593657352736173217350739053763254714371507140715341437032707310)) = box27658_4_gram54_run0 := by decide +kernel

private def box27658_4_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram54_run0.bind (run row27658Orientation.signs 6 0x716565a3a352a321a3b9a9b6))).map Grid.toRows)
private def box27658_4_gram54_run32 : Option (Grid 12) := box27658_4_gram54_run32Rows.map Grid.ofRows
private theorem box27658_4_gram54_run32_eq : (box27658_4_gram54_run0.bind (run row27658Orientation.signs 6 0x716565a3a352a321a3b9a9b6)) = box27658_4_gram54_run32 := by decide +kernel

private theorem box27658_4_gram54_run : box27658_4_gram53_left.bind (run row27658Orientation.signs 38 0x716565a3a352a321a3b9a9b6a296b6a5a165b5936573527392536132a3515341954065baa9b6b6a5a165b384b593657352736173217350739053763254714371507140715341437032707310) = box27658_4_gram54_run32 :=
  run_from_eq row27658Orientation.signs 32 6 0x716565a3a352a321a3b9a9b6a296b6a5a165b5936573527392536132a3515341954065baa9b6b6a5a165b384b593657352736173217350739053763254714371507140715341437032707310 box27658_4_gram54_run0_eq (box27658_4_gram54_run32_eq)

def box27658_4_gram54 : Tree 12 := .close 38 0x716565a3a352a321a3b9a9b6a296b6a5a165b5936573527392536132a3515341954065baa9b6b6a5a165b384b593657352736173217350739053763254714371507140715341437032707310
private theorem box27658_4_gram54_checked : box27658_4_gram54.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram53_left = true :=
  Tree.checkToFrom_close_eq box27658_4_gram54_run (by decide +kernel)

private def box27658_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram53_right.bind (run row27658Orientation.signs 32 0x705252bab587b287a296b7a5b2a5a975b593a763a753b352a352a3b9a9b6a296b6a5b2a5b593b352a351b29065baa9b6b2a6a296b6a5a165b59392709740954065baa9b6b6a5b59390536532b740954065bab084b5935273905361325341504140319540b384905385718471547143715071))).map Grid.toRows)
private def box27658_4_gram55_run0 : Option (Grid 12) := box27658_4_gram55_run0Rows.map Grid.ofRows
private theorem box27658_4_gram55_run0_eq : (box27658_4_gram53_right.bind (run row27658Orientation.signs 32 0x705252bab587b287a296b7a5b2a5a975b593a763a753b352a352a3b9a9b6a296b6a5b2a5b593b352a351b29065baa9b6b2a6a296b6a5a165b59392709740954065baa9b6b6a5b59390536532b740954065bab084b5935273905361325341504140319540b384905385718471547143715071)) = box27658_4_gram55_run0 := by decide +kernel

private def box27658_4_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram55_run0.bind (run row27658Orientation.signs 25 0x705252bab587b287a296b7a5b2a5a975b593a763a753b352a352a3b9a9b6a296b6a5b2a5b593b352a351b29065baa9b6b2a6))).map Grid.toRows)
private def box27658_4_gram55_run32 : Option (Grid 12) := box27658_4_gram55_run32Rows.map Grid.ofRows
private theorem box27658_4_gram55_run32_eq : (box27658_4_gram55_run0.bind (run row27658Orientation.signs 25 0x705252bab587b287a296b7a5b2a5a975b593a763a753b352a352a3b9a9b6a296b6a5b2a5b593b352a351b29065baa9b6b2a6)) = box27658_4_gram55_run32 := by decide +kernel

private theorem box27658_4_gram55_run : box27658_4_gram53_right.bind (run row27658Orientation.signs 57 0x705252bab587b287a296b7a5b2a5a975b593a763a753b352a352a3b9a9b6a296b6a5b2a5b593b352a351b29065baa9b6b2a6a296b6a5a165b59392709740954065baa9b6b6a5b59390536532b740954065bab084b5935273905361325341504140319540b384905385718471547143715071) = box27658_4_gram55_run32 :=
  run_from_eq row27658Orientation.signs 32 25 0x705252bab587b287a296b7a5b2a5a975b593a763a753b352a352a3b9a9b6a296b6a5b2a5b593b352a351b29065baa9b6b2a6a296b6a5a165b59392709740954065baa9b6b6a5b59390536532b740954065bab084b5935273905361325341504140319540b384905385718471547143715071 box27658_4_gram55_run0_eq (box27658_4_gram55_run32_eq)

def box27658_4_gram55 : Tree 12 := .close 57 0x705252bab587b287a296b7a5b2a5a975b593a763a753b352a352a3b9a9b6a296b6a5b2a5b593b352a351b29065baa9b6b2a6a296b6a5a165b59392709740954065baa9b6b6a5b59390536532b740954065bab084b5935273905361325341504140319540b384905385718471547143715071
private theorem box27658_4_gram55_checked : box27658_4_gram55.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram53_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram55_run (by decide +kernel)

def box27658_4_gram53 : Tree 12 := .split 19 0x954065bab593905395405073905353414031b384617321736152763265324371827032707310 1 7 (-109591122317611) box27658_4_gram54 box27658_4_gram55
private theorem box27658_4_gram53_checked : box27658_4_gram53.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram52_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram53_run box27658_4_gram53_left_eq box27658_4_gram53_right_eq box27658_4_gram54_checked box27658_4_gram55_checked

private def box27658_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram52_right.bind (run row27658Orientation.signs 24 0x65a36573a352a261a3515341a3b9a9b6b6a54375a165b384b59365735273617321737632437153414370327021707310))).map Grid.toRows)
private def box27658_4_gram56_run0 : Option (Grid 12) := box27658_4_gram56_run0Rows.map Grid.ofRows
private theorem box27658_4_gram56_run0_eq : (box27658_4_gram52_right.bind (run row27658Orientation.signs 24 0x65a36573a352a261a3515341a3b9a9b6b6a54375a165b384b59365735273617321737632437153414370327021707310)) = box27658_4_gram56_run0 := by decide +kernel

private theorem box27658_4_gram56_run : box27658_4_gram52_right.bind (run row27658Orientation.signs 24 0x65a36573a352a261a3515341a3b9a9b6b6a54375a165b384b59365735273617321737632437153414370327021707310) = box27658_4_gram56_run0 :=
  box27658_4_gram56_run0_eq

def box27658_4_gram56 : Tree 12 := .close 24 0x65a36573a352a261a3515341a3b9a9b6b6a54375a165b384b59365735273617321737632437153414370327021707310
private theorem box27658_4_gram56_checked : box27658_4_gram56.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram52_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram56_run (by decide +kernel)

def box27658_4_gram52 : Tree 12 := .split 20 0x9540b38490535341435095409053504140314350b540954085415341504140314350547143715071 0 7 (100036868628963) box27658_4_gram53 box27658_4_gram56
private theorem box27658_4_gram52_checked : box27658_4_gram52.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram50_right = true :=
  Tree.checkToFrom_split_eq box27658_4_gram52_run box27658_4_gram52_left_eq box27658_4_gram52_right_eq box27658_4_gram53_checked box27658_4_gram56_checked

def box27658_4_gram50 : Tree 12 := .split 5 0xb083b384435080715071 1 7 (-115490134553971) box27658_4_gram51 box27658_4_gram52
theorem box27658_4_gram50_checked : box27658_4_gram50.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram30_right = true :=
  Tree.checkToFrom_split_eq box27658_4_gram50_run box27658_4_gram50_left_eq box27658_4_gram50_right_eq box27658_4_gram51_checked box27658_4_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
