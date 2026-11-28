module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_1_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram454_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_1_gram455_run0 : Option (Grid 12) := box27686_1_gram455_run0Rows.map Grid.ofRows
private theorem box27686_1_gram455_run0_eq : (box27686_1_gram454_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_1_gram455_run0 := by decide +kernel

private theorem box27686_1_gram455_run : box27686_1_gram454_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_1_gram455_run0 :=
  box27686_1_gram455_run0_eq

private def box27686_1_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram455_run0 0 0 3 7 (94865629216979) false).map Grid.toRows)
private def box27686_1_gram455_left : Option (Grid 12) := box27686_1_gram455_leftRows.map Grid.ofRows
private theorem box27686_1_gram455_left_eq : splitChild? row27686Orientation.signs box27686_1_gram455_run0 0 0 3 7 (94865629216979) false = box27686_1_gram455_left := by decide +kernel

private def box27686_1_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram455_run0 0 0 3 7 (94865629216979) true).map Grid.toRows)
private def box27686_1_gram455_right : Option (Grid 12) := box27686_1_gram455_rightRows.map Grid.ofRows
private theorem box27686_1_gram455_right_eq : splitChild? row27686Orientation.signs box27686_1_gram455_run0 0 0 3 7 (94865629216979) true = box27686_1_gram455_right := by decide +kernel

private def box27686_1_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram455_left.bind (run row27686Orientation.signs 5 0x97833270983080737031))).map Grid.toRows)
private def box27686_1_gram456_run0 : Option (Grid 12) := box27686_1_gram456_run0Rows.map Grid.ofRows
private theorem box27686_1_gram456_run0_eq : (box27686_1_gram455_left.bind (run row27686Orientation.signs 5 0x97833270983080737031)) = box27686_1_gram456_run0 := by decide +kernel

private theorem box27686_1_gram456_run : box27686_1_gram455_left.bind (run row27686Orientation.signs 5 0x97833270983080737031) = box27686_1_gram456_run0 :=
  box27686_1_gram456_run0_eq

private def box27686_1_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram456_run0 0 0 1 7 (-26020829667961) false).map Grid.toRows)
private def box27686_1_gram456_left : Option (Grid 12) := box27686_1_gram456_leftRows.map Grid.ofRows
private theorem box27686_1_gram456_left_eq : splitChild? row27686Orientation.signs box27686_1_gram456_run0 0 0 1 7 (-26020829667961) false = box27686_1_gram456_left := by decide +kernel

private def box27686_1_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram456_run0 0 0 1 7 (-26020829667961) true).map Grid.toRows)
private def box27686_1_gram456_right : Option (Grid 12) := box27686_1_gram456_rightRows.map Grid.ofRows
private theorem box27686_1_gram456_right_eq : splitChild? row27686Orientation.signs box27686_1_gram456_run0 0 0 1 7 (-26020829667961) true = box27686_1_gram456_right := by decide +kernel

private def box27686_1_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram456_left.bind (run row27686Orientation.signs 32 0xa871874184909840719491748193978391838173807387a14081847187419031918091748493819397838073984387a184a198714371973184a0849043a7917491738173a073a471a3717031))).map Grid.toRows)
private def box27686_1_gram457_run0 : Option (Grid 12) := box27686_1_gram457_run0Rows.map Grid.ofRows
private theorem box27686_1_gram457_run0_eq : (box27686_1_gram456_left.bind (run row27686Orientation.signs 32 0xa871874184909840719491748193978391838173807387a14081847187419031918091748493819397838073984387a184a198714371973184a0849043a7917491738173a073a471a3717031)) = box27686_1_gram457_run0 := by decide +kernel

private def box27686_1_gram457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram457_run0.bind (run row27686Orientation.signs 6 0xa87187418490984071949174))).map Grid.toRows)
private def box27686_1_gram457_run32 : Option (Grid 12) := box27686_1_gram457_run32Rows.map Grid.ofRows
private theorem box27686_1_gram457_run32_eq : (box27686_1_gram457_run0.bind (run row27686Orientation.signs 6 0xa87187418490984071949174)) = box27686_1_gram457_run32 := by decide +kernel

private theorem box27686_1_gram457_run : box27686_1_gram456_left.bind (run row27686Orientation.signs 38 0xa871874184909840719491748193978391838173807387a14081847187419031918091748493819397838073984387a184a198714371973184a0849043a7917491738173a073a471a3717031) = box27686_1_gram457_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xa871874184909840719491748193978391838173807387a14081847187419031918091748493819397838073984387a184a198714371973184a0849043a7917491738173a073a471a3717031 box27686_1_gram457_run0_eq (box27686_1_gram457_run32_eq)

def box27686_1_gram457 : Tree 12 := .close 38 0xa871874184909840719491748193978391838173807387a14081847187419031918091748493819397838073984387a184a198714371973184a0849043a7917491738173a073a471a3717031
private theorem box27686_1_gram457_checked : box27686_1_gram457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram456_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram457_run (by decide +kernel)

private def box27686_1_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram456_right.bind (run row27686Orientation.signs 15 0x76536320321021303210607253717651213032108173217387a175a17031))).map Grid.toRows)
private def box27686_1_gram458_run0 : Option (Grid 12) := box27686_1_gram458_run0Rows.map Grid.ofRows
private theorem box27686_1_gram458_run0_eq : (box27686_1_gram456_right.bind (run row27686Orientation.signs 15 0x76536320321021303210607253717651213032108173217387a175a17031)) = box27686_1_gram458_run0 := by decide +kernel

private theorem box27686_1_gram458_run : box27686_1_gram456_right.bind (run row27686Orientation.signs 15 0x76536320321021303210607253717651213032108173217387a175a17031) = box27686_1_gram458_run0 :=
  box27686_1_gram458_run0_eq

private def box27686_1_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram458_run0 0 0 1 10 (73523893501957) false).map Grid.toRows)
private def box27686_1_gram458_left : Option (Grid 12) := box27686_1_gram458_leftRows.map Grid.ofRows
private theorem box27686_1_gram458_left_eq : splitChild? row27686Orientation.signs box27686_1_gram458_run0 0 0 1 10 (73523893501957) false = box27686_1_gram458_left := by decide +kernel

private def box27686_1_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram458_run0 0 0 1 10 (73523893501957) true).map Grid.toRows)
private def box27686_1_gram458_right : Option (Grid 12) := box27686_1_gram458_rightRows.map Grid.ofRows
private theorem box27686_1_gram458_right_eq : splitChild? row27686Orientation.signs box27686_1_gram458_run0 0 0 1 10 (73523893501957) true = box27686_1_gram458_right := by decide +kernel

private def box27686_1_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram458_left.bind (run row27686Orientation.signs 30 0x82655263856286718571762163a886a561a5a68582658573827352738173a6537653635287a18571537186208273527381738073607287a175a1a371))).map Grid.toRows)
private def box27686_1_gram459_run0 : Option (Grid 12) := box27686_1_gram459_run0Rows.map Grid.ofRows
private theorem box27686_1_gram459_run0_eq : (box27686_1_gram458_left.bind (run row27686Orientation.signs 30 0x82655263856286718571762163a886a561a5a68582658573827352738173a6537653635287a18571537186208273527381738073607287a175a1a371)) = box27686_1_gram459_run0 := by decide +kernel

private theorem box27686_1_gram459_run : box27686_1_gram458_left.bind (run row27686Orientation.signs 30 0x82655263856286718571762163a886a561a5a68582658573827352738173a6537653635287a18571537186208273527381738073607287a175a1a371) = box27686_1_gram459_run0 :=
  box27686_1_gram459_run0_eq

def box27686_1_gram459 : Tree 12 := .close 30 0x82655263856286718571762163a886a561a5a68582658573827352738173a6537653635287a18571537186208273527381738073607287a175a1a371
private theorem box27686_1_gram459_checked : box27686_1_gram459.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram458_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram459_run (by decide +kernel)

private def box27686_1_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram458_right.bind (run row27686Orientation.signs 23 0x52868675826582735263762163a886a561a5a6858573a65386537653635287a1857153715273817387a175a1a371))).map Grid.toRows)
private def box27686_1_gram460_run0 : Option (Grid 12) := box27686_1_gram460_run0Rows.map Grid.ofRows
private theorem box27686_1_gram460_run0_eq : (box27686_1_gram458_right.bind (run row27686Orientation.signs 23 0x52868675826582735263762163a886a561a5a6858573a65386537653635287a1857153715273817387a175a1a371)) = box27686_1_gram460_run0 := by decide +kernel

private theorem box27686_1_gram460_run : box27686_1_gram458_right.bind (run row27686Orientation.signs 23 0x52868675826582735263762163a886a561a5a6858573a65386537653635287a1857153715273817387a175a1a371) = box27686_1_gram460_run0 :=
  box27686_1_gram460_run0_eq

def box27686_1_gram460 : Tree 12 := .close 23 0x52868675826582735263762163a886a561a5a6858573a65386537653635287a1857153715273817387a175a1a371
private theorem box27686_1_gram460_checked : box27686_1_gram460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram458_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram460_run (by decide +kernel)

def box27686_1_gram458 : Tree 12 := .split 15 0x76536320321021303210607253717651213032108173217387a175a17031 1 10 (73523893501957) box27686_1_gram459 box27686_1_gram460
private theorem box27686_1_gram458_checked : box27686_1_gram458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram456_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram458_run box27686_1_gram458_left_eq box27686_1_gram458_right_eq box27686_1_gram459_checked box27686_1_gram460_checked

def box27686_1_gram456 : Tree 12 := .split 5 0x97833270983080737031 1 7 (-26020829667961) box27686_1_gram457 box27686_1_gram458
private theorem box27686_1_gram456_checked : box27686_1_gram456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram455_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram456_run box27686_1_gram456_left_eq box27686_1_gram456_right_eq box27686_1_gram457_checked box27686_1_gram458_checked

private def box27686_1_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram455_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_1_gram461_run0 : Option (Grid 12) := box27686_1_gram461_run0Rows.map Grid.ofRows
private theorem box27686_1_gram461_run0_eq : (box27686_1_gram455_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_1_gram461_run0 := by decide +kernel

private theorem box27686_1_gram461_run : box27686_1_gram455_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_1_gram461_run0 :=
  box27686_1_gram461_run0_eq

private def box27686_1_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram461_run0 0 0 1 7 (-26020829667961) false).map Grid.toRows)
private def box27686_1_gram461_left : Option (Grid 12) := box27686_1_gram461_leftRows.map Grid.ofRows
private theorem box27686_1_gram461_left_eq : splitChild? row27686Orientation.signs box27686_1_gram461_run0 0 0 1 7 (-26020829667961) false = box27686_1_gram461_left := by decide +kernel

private def box27686_1_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram461_run0 0 0 1 7 (-26020829667961) true).map Grid.toRows)
private def box27686_1_gram461_right : Option (Grid 12) := box27686_1_gram461_rightRows.map Grid.ofRows
private theorem box27686_1_gram461_right_eq : splitChild? row27686Orientation.signs box27686_1_gram461_run0 0 0 1 7 (-26020829667961) true = box27686_1_gram461_right := by decide +kernel

private def box27686_1_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram461_left.bind (run row27686Orientation.signs 32 0x87418490984084a7a48771948193978391838173807387a14081987184719741874190318490917481939783918381739843914387a184a14081437184a08490983084a743a78173a073807387a1a471a3717031))).map Grid.toRows)
private def box27686_1_gram462_run0 : Option (Grid 12) := box27686_1_gram462_run0Rows.map Grid.ofRows
private theorem box27686_1_gram462_run0_eq : (box27686_1_gram461_left.bind (run row27686Orientation.signs 32 0x87418490984084a7a48771948193978391838173807387a14081987184719741874190318490917481939783918381739843914387a184a14081437184a08490983084a743a78173a073807387a1a471a3717031)) = box27686_1_gram462_run0 := by decide +kernel

private def box27686_1_gram462_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram462_run0.bind (run row27686Orientation.signs 10 0x87418490984084a7a48771948193978391838173))).map Grid.toRows)
private def box27686_1_gram462_run32 : Option (Grid 12) := box27686_1_gram462_run32Rows.map Grid.ofRows
private theorem box27686_1_gram462_run32_eq : (box27686_1_gram462_run0.bind (run row27686Orientation.signs 10 0x87418490984084a7a48771948193978391838173)) = box27686_1_gram462_run32 := by decide +kernel

private theorem box27686_1_gram462_run : box27686_1_gram461_left.bind (run row27686Orientation.signs 42 0x87418490984084a7a48771948193978391838173807387a14081987184719741874190318490917481939783918381739843914387a184a14081437184a08490983084a743a78173a073807387a1a471a3717031) = box27686_1_gram462_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x87418490984084a7a48771948193978391838173807387a14081987184719741874190318490917481939783918381739843914387a184a14081437184a08490983084a743a78173a073807387a1a471a3717031 box27686_1_gram462_run0_eq (box27686_1_gram462_run32_eq)

def box27686_1_gram462 : Tree 12 := .close 42 0x87418490984084a7a48771948193978391838173807387a14081987184719741874190318490917481939783918381739843914387a184a14081437184a08490983084a743a78173a073807387a1a471a3717031
private theorem box27686_1_gram462_checked : box27686_1_gram462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram461_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram462_run (by decide +kernel)

private def box27686_1_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram461_right.bind (run row27686Orientation.signs 5 0x81732173327043717031))).map Grid.toRows)
private def box27686_1_gram463_run0 : Option (Grid 12) := box27686_1_gram463_run0Rows.map Grid.ofRows
private theorem box27686_1_gram463_run0_eq : (box27686_1_gram461_right.bind (run row27686Orientation.signs 5 0x81732173327043717031)) = box27686_1_gram463_run0 := by decide +kernel

private theorem box27686_1_gram463_run : box27686_1_gram461_right.bind (run row27686Orientation.signs 5 0x81732173327043717031) = box27686_1_gram463_run0 :=
  box27686_1_gram463_run0_eq

private def box27686_1_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram463_run0 0 0 1 10 (73523893501957) false).map Grid.toRows)
private def box27686_1_gram463_left : Option (Grid 12) := box27686_1_gram463_leftRows.map Grid.ofRows
private theorem box27686_1_gram463_left_eq : splitChild? row27686Orientation.signs box27686_1_gram463_run0 0 0 1 10 (73523893501957) false = box27686_1_gram463_left := by decide +kernel

private def box27686_1_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram463_run0 0 0 1 10 (73523893501957) true).map Grid.toRows)
private def box27686_1_gram463_right : Option (Grid 12) := box27686_1_gram463_rightRows.map Grid.ofRows
private theorem box27686_1_gram463_right_eq : splitChild? row27686Orientation.signs box27686_1_gram463_run0 0 0 1 10 (73523893501957) true = box27686_1_gram463_right := by decide +kernel

private def box27686_1_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram463_left.bind (run row27686Orientation.signs 32 0x9783b183765364516320b39861a5a685607287a184a140818571984086408573817380737653914387a184a16451405184906320b78381738073507360725471537184a787a175a1a471a271))).map Grid.toRows)
private def box27686_1_gram464_run0 : Option (Grid 12) := box27686_1_gram464_run0Rows.map Grid.ofRows
private theorem box27686_1_gram464_run0_eq : (box27686_1_gram463_left.bind (run row27686Orientation.signs 32 0x9783b183765364516320b39861a5a685607287a184a140818571984086408573817380737653914387a184a16451405184906320b78381738073507360725471537184a787a175a1a471a271)) = box27686_1_gram464_run0 := by decide +kernel

private def box27686_1_gram464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram464_run0.bind (run row27686Orientation.signs 6 0x9783b183765364516320b398))).map Grid.toRows)
private def box27686_1_gram464_run32 : Option (Grid 12) := box27686_1_gram464_run32Rows.map Grid.ofRows
private theorem box27686_1_gram464_run32_eq : (box27686_1_gram464_run0.bind (run row27686Orientation.signs 6 0x9783b183765364516320b398)) = box27686_1_gram464_run32 := by decide +kernel

private theorem box27686_1_gram464_run : box27686_1_gram463_left.bind (run row27686Orientation.signs 38 0x9783b183765364516320b39861a5a685607287a184a140818571984086408573817380737653914387a184a16451405184906320b78381738073507360725471537184a787a175a1a471a271) = box27686_1_gram464_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x9783b183765364516320b39861a5a685607287a184a140818571984086408573817380737653914387a184a16451405184906320b78381738073507360725471537184a787a175a1a471a271 box27686_1_gram464_run0_eq (box27686_1_gram464_run32_eq)

private def box27686_1_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram464_run32 0 0 3 7 (100937389763005) false).map Grid.toRows)
private def box27686_1_gram464_left : Option (Grid 12) := box27686_1_gram464_leftRows.map Grid.ofRows
private theorem box27686_1_gram464_left_eq : splitChild? row27686Orientation.signs box27686_1_gram464_run32 0 0 3 7 (100937389763005) false = box27686_1_gram464_left := by decide +kernel

private def box27686_1_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram464_run32 0 0 3 7 (100937389763005) true).map Grid.toRows)
private def box27686_1_gram464_right : Option (Grid 12) := box27686_1_gram464_rightRows.map Grid.ofRows
private theorem box27686_1_gram464_right_eq : splitChild? row27686Orientation.signs box27686_1_gram464_run32 0 0 3 7 (100937389763005) true = box27686_1_gram464_right := by decide +kernel

private def box27686_1_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram464_left.bind (run row27686Orientation.signs 24 0x80538562536286717621218063a886a561a5826585738273527381738073a653635287a1327052738173a37153717031))).map Grid.toRows)
private def box27686_1_gram465_run0 : Option (Grid 12) := box27686_1_gram465_run0Rows.map Grid.ofRows
private theorem box27686_1_gram465_run0_eq : (box27686_1_gram464_left.bind (run row27686Orientation.signs 24 0x80538562536286717621218063a886a561a5826585738273527381738073a653635287a1327052738173a37153717031)) = box27686_1_gram465_run0 := by decide +kernel

private theorem box27686_1_gram465_run : box27686_1_gram464_left.bind (run row27686Orientation.signs 24 0x80538562536286717621218063a886a561a5826585738273527381738073a653635287a1327052738173a37153717031) = box27686_1_gram465_run0 :=
  box27686_1_gram465_run0_eq

def box27686_1_gram465 : Tree 12 := .close 24 0x80538562536286717621218063a886a561a5826585738273527381738073a653635287a1327052738173a37153717031
private theorem box27686_1_gram465_checked : box27686_1_gram465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram464_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram465_run (by decide +kernel)

private def box27686_1_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram464_right.bind (run row27686Orientation.signs 32 0x31203287218782b686758562867176212180762060a996b8b29761a5a6858265a97497838573827352738173807397536072615287a1b78185719541983192a02180327086408265a974b193a983918385738273527381732173a073807376536072a371537170313270))).map Grid.toRows)
private def box27686_1_gram466_run0 : Option (Grid 12) := box27686_1_gram466_run0Rows.map Grid.ofRows
private theorem box27686_1_gram466_run0_eq : (box27686_1_gram464_right.bind (run row27686Orientation.signs 32 0x31203287218782b686758562867176212180762060a996b8b29761a5a6858265a97497838573827352738173807397536072615287a1b78185719541983192a02180327086408265a974b193a983918385738273527381732173a073807376536072a371537170313270)) = box27686_1_gram466_run0 := by decide +kernel

private def box27686_1_gram466_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram466_run0.bind (run row27686Orientation.signs 21 0x31203287218782b686758562867176212180762060a996b8b29761a5a6858265a9749783857382735273))).map Grid.toRows)
private def box27686_1_gram466_run32 : Option (Grid 12) := box27686_1_gram466_run32Rows.map Grid.ofRows
private theorem box27686_1_gram466_run32_eq : (box27686_1_gram466_run0.bind (run row27686Orientation.signs 21 0x31203287218782b686758562867176212180762060a996b8b29761a5a6858265a9749783857382735273)) = box27686_1_gram466_run32 := by decide +kernel

private theorem box27686_1_gram466_run : box27686_1_gram464_right.bind (run row27686Orientation.signs 53 0x31203287218782b686758562867176212180762060a996b8b29761a5a6858265a97497838573827352738173807397536072615287a1b78185719541983192a02180327086408265a974b193a983918385738273527381732173a073807376536072a371537170313270) = box27686_1_gram466_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x31203287218782b686758562867176212180762060a996b8b29761a5a6858265a97497838573827352738173807397536072615287a1b78185719541983192a02180327086408265a974b193a983918385738273527381732173a073807376536072a371537170313270 box27686_1_gram466_run0_eq (box27686_1_gram466_run32_eq)

def box27686_1_gram466 : Tree 12 := .close 53 0x31203287218782b686758562867176212180762060a996b8b29761a5a6858265a97497838573827352738173807397536072615287a1b78185719541983192a02180327086408265a974b193a983918385738273527381732173a073807376536072a371537170313270
private theorem box27686_1_gram466_checked : box27686_1_gram466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram464_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram466_run (by decide +kernel)

def box27686_1_gram464 : Tree 12 := .split 38 0x9783b183765364516320b39861a5a685607287a184a140818571984086408573817380737653914387a184a16451405184906320b78381738073507360725471537184a787a175a1a471a271 3 7 (100937389763005) box27686_1_gram465 box27686_1_gram466
private theorem box27686_1_gram464_checked : box27686_1_gram464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram463_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram464_run box27686_1_gram464_left_eq box27686_1_gram464_right_eq box27686_1_gram465_checked box27686_1_gram466_checked

private def box27686_1_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram463_right.bind (run row27686Orientation.signs 15 0x76536451405198406320607284a15471849084a78073507387a175a1a471))).map Grid.toRows)
private def box27686_1_gram467_run0 : Option (Grid 12) := box27686_1_gram467_run0Rows.map Grid.ofRows
private theorem box27686_1_gram467_run0_eq : (box27686_1_gram463_right.bind (run row27686Orientation.signs 15 0x76536451405198406320607284a15471849084a78073507387a175a1a471)) = box27686_1_gram467_run0 := by decide +kernel

private theorem box27686_1_gram467_run : box27686_1_gram463_right.bind (run row27686Orientation.signs 15 0x76536451405198406320607284a15471849084a78073507387a175a1a471) = box27686_1_gram467_run0 :=
  box27686_1_gram467_run0_eq

private def box27686_1_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram467_run0 0 0 3 7 (100937389763005) false).map Grid.toRows)
private def box27686_1_gram467_left : Option (Grid 12) := box27686_1_gram467_leftRows.map Grid.ofRows
private theorem box27686_1_gram467_left_eq : splitChild? row27686Orientation.signs box27686_1_gram467_run0 0 0 3 7 (100937389763005) false = box27686_1_gram467_left := by decide +kernel

private def box27686_1_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram467_run0 0 0 3 7 (100937389763005) true).map Grid.toRows)
private def box27686_1_gram467_right : Option (Grid 12) := box27686_1_gram467_rightRows.map Grid.ofRows
private theorem box27686_1_gram467_right_eq : splitChild? row27686Orientation.signs box27686_1_gram467_run0 0 0 3 7 (100937389763005) true = box27686_1_gram467_right := by decide +kernel

private def box27686_1_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram467_left.bind (run row27686Orientation.signs 25 0x8265526385628671762163a886a561a5a685826585738273a6537653635287a1327086406320527381736072a37153717031))).map Grid.toRows)
private def box27686_1_gram468_run0 : Option (Grid 12) := box27686_1_gram468_run0Rows.map Grid.ofRows
private theorem box27686_1_gram468_run0_eq : (box27686_1_gram467_left.bind (run row27686Orientation.signs 25 0x8265526385628671762163a886a561a5a685826585738273a6537653635287a1327086406320527381736072a37153717031)) = box27686_1_gram468_run0 := by decide +kernel

private theorem box27686_1_gram468_run : box27686_1_gram467_left.bind (run row27686Orientation.signs 25 0x8265526385628671762163a886a561a5a685826585738273a6537653635287a1327086406320527381736072a37153717031) = box27686_1_gram468_run0 :=
  box27686_1_gram468_run0_eq

def box27686_1_gram468 : Tree 12 := .close 25 0x8265526385628671762163a886a561a5a685826585738273a6537653635287a1327086406320527381736072a37153717031
private theorem box27686_1_gram468_checked : box27686_1_gram468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram467_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram468_run (by decide +kernel)

private def box27686_1_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram467_right.bind (run row27686Orientation.signs 32 0x8265526385628671762186b996b863a886a561a5a6858265a653765396726352857192a0984086406320a9749783857382735273217380739753a072607287a184a1a27140519541503132709840a983918381732173a0738073507376539143a371537143717031))).map Grid.toRows)
private def box27686_1_gram469_run0 : Option (Grid 12) := box27686_1_gram469_run0Rows.map Grid.ofRows
private theorem box27686_1_gram469_run0_eq : (box27686_1_gram467_right.bind (run row27686Orientation.signs 32 0x8265526385628671762186b996b863a886a561a5a6858265a653765396726352857192a0984086406320a9749783857382735273217380739753a072607287a184a1a27140519541503132709840a983918381732173a0738073507376539143a371537143717031)) = box27686_1_gram469_run0 := by decide +kernel

private def box27686_1_gram469_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram469_run0.bind (run row27686Orientation.signs 20 0x8265526385628671762186b996b863a886a561a5a6858265a653765396726352857192a098408640))).map Grid.toRows)
private def box27686_1_gram469_run32 : Option (Grid 12) := box27686_1_gram469_run32Rows.map Grid.ofRows
private theorem box27686_1_gram469_run32_eq : (box27686_1_gram469_run0.bind (run row27686Orientation.signs 20 0x8265526385628671762186b996b863a886a561a5a6858265a653765396726352857192a098408640)) = box27686_1_gram469_run32 := by decide +kernel

private theorem box27686_1_gram469_run : box27686_1_gram467_right.bind (run row27686Orientation.signs 52 0x8265526385628671762186b996b863a886a561a5a6858265a653765396726352857192a0984086406320a9749783857382735273217380739753a072607287a184a1a27140519541503132709840a983918381732173a0738073507376539143a371537143717031) = box27686_1_gram469_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x8265526385628671762186b996b863a886a561a5a6858265a653765396726352857192a0984086406320a9749783857382735273217380739753a072607287a184a1a27140519541503132709840a983918381732173a0738073507376539143a371537143717031 box27686_1_gram469_run0_eq (box27686_1_gram469_run32_eq)

def box27686_1_gram469 : Tree 12 := .close 52 0x8265526385628671762186b996b863a886a561a5a6858265a653765396726352857192a0984086406320a9749783857382735273217380739753a072607287a184a1a27140519541503132709840a983918381732173a0738073507376539143a371537143717031
private theorem box27686_1_gram469_checked : box27686_1_gram469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram467_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram469_run (by decide +kernel)

def box27686_1_gram467 : Tree 12 := .split 15 0x76536451405198406320607284a15471849084a78073507387a175a1a471 3 7 (100937389763005) box27686_1_gram468 box27686_1_gram469
private theorem box27686_1_gram467_checked : box27686_1_gram467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram463_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram467_run box27686_1_gram467_left_eq box27686_1_gram467_right_eq box27686_1_gram468_checked box27686_1_gram469_checked

def box27686_1_gram463 : Tree 12 := .split 5 0x81732173327043717031 1 10 (73523893501957) box27686_1_gram464 box27686_1_gram467
private theorem box27686_1_gram463_checked : box27686_1_gram463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram461_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram463_run box27686_1_gram463_left_eq box27686_1_gram463_right_eq box27686_1_gram464_checked box27686_1_gram467_checked

def box27686_1_gram461 : Tree 12 := .split 1 0x9230 1 7 (-26020829667961) box27686_1_gram462 box27686_1_gram463
private theorem box27686_1_gram461_checked : box27686_1_gram461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram455_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram461_run box27686_1_gram461_left_eq box27686_1_gram461_right_eq box27686_1_gram462_checked box27686_1_gram463_checked

def box27686_1_gram455 : Tree 12 := .split 1 0x87a1 3 7 (94865629216979) box27686_1_gram456 box27686_1_gram461
theorem box27686_1_gram455_checked : box27686_1_gram455.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram454_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram455_run box27686_1_gram455_left_eq box27686_1_gram455_right_eq box27686_1_gram456_checked box27686_1_gram461_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
