module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_0_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram452_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_0_gram453_run0 : Option (Grid 12) := box27686_0_gram453_run0Rows.map Grid.ofRows
private theorem box27686_0_gram453_run0_eq : (box27686_0_gram452_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_0_gram453_run0 := by decide +kernel

private theorem box27686_0_gram453_run : box27686_0_gram452_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_0_gram453_run0 :=
  box27686_0_gram453_run0_eq

private def box27686_0_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram453_run0 0 0 3 7 (94562037123801) false).map Grid.toRows)
private def box27686_0_gram453_left : Option (Grid 12) := box27686_0_gram453_leftRows.map Grid.ofRows
private theorem box27686_0_gram453_left_eq : splitChild? row27686Orientation.signs box27686_0_gram453_run0 0 0 3 7 (94562037123801) false = box27686_0_gram453_left := by decide +kernel

private def box27686_0_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram453_run0 0 0 3 7 (94562037123801) true).map Grid.toRows)
private def box27686_0_gram453_right : Option (Grid 12) := box27686_0_gram453_rightRows.map Grid.ofRows
private theorem box27686_0_gram453_right_eq : splitChild? row27686Orientation.signs box27686_0_gram453_run0 0 0 3 7 (94562037123801) true = box27686_0_gram453_right := by decide +kernel

private def box27686_0_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram453_left.bind (run row27686Orientation.signs 5 0x97833270983080737031))).map Grid.toRows)
private def box27686_0_gram454_run0 : Option (Grid 12) := box27686_0_gram454_run0Rows.map Grid.ofRows
private theorem box27686_0_gram454_run0_eq : (box27686_0_gram453_left.bind (run row27686Orientation.signs 5 0x97833270983080737031)) = box27686_0_gram454_run0 := by decide +kernel

private theorem box27686_0_gram454_run : box27686_0_gram453_left.bind (run row27686Orientation.signs 5 0x97833270983080737031) = box27686_0_gram454_run0 :=
  box27686_0_gram454_run0_eq

private def box27686_0_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram454_run0 0 0 1 7 (-25507548262540) false).map Grid.toRows)
private def box27686_0_gram454_left : Option (Grid 12) := box27686_0_gram454_leftRows.map Grid.ofRows
private theorem box27686_0_gram454_left_eq : splitChild? row27686Orientation.signs box27686_0_gram454_run0 0 0 1 7 (-25507548262540) false = box27686_0_gram454_left := by decide +kernel

private def box27686_0_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram454_run0 0 0 1 7 (-25507548262540) true).map Grid.toRows)
private def box27686_0_gram454_right : Option (Grid 12) := box27686_0_gram454_rightRows.map Grid.ofRows
private theorem box27686_0_gram454_right_eq : splitChild? row27686Orientation.signs box27686_0_gram454_run0 0 0 1 7 (-25507548262540) true = box27686_0_gram454_right := by decide +kernel

private def box27686_0_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram454_left.bind (run row27686Orientation.signs 32 0x87418490984084a7a48771948193978391838173807387a1408184718741903184909180984091748493819397838173807387a184a1987143719731403184a084909180983043a791748173a073807387a1a471a37143717031))).map Grid.toRows)
private def box27686_0_gram455_run0 : Option (Grid 12) := box27686_0_gram455_run0Rows.map Grid.ofRows
private theorem box27686_0_gram455_run0_eq : (box27686_0_gram454_left.bind (run row27686Orientation.signs 32 0x87418490984084a7a48771948193978391838173807387a1408184718741903184909180984091748493819397838173807387a184a1987143719731403184a084909180983043a791748173a073807387a1a471a37143717031)) = box27686_0_gram455_run0 := by decide +kernel

private def box27686_0_gram455_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram455_run0.bind (run row27686Orientation.signs 13 0x87418490984084a7a48771948193978391838173807387a14081))).map Grid.toRows)
private def box27686_0_gram455_run32 : Option (Grid 12) := box27686_0_gram455_run32Rows.map Grid.ofRows
private theorem box27686_0_gram455_run32_eq : (box27686_0_gram455_run0.bind (run row27686Orientation.signs 13 0x87418490984084a7a48771948193978391838173807387a14081)) = box27686_0_gram455_run32 := by decide +kernel

private theorem box27686_0_gram455_run : box27686_0_gram454_left.bind (run row27686Orientation.signs 45 0x87418490984084a7a48771948193978391838173807387a1408184718741903184909180984091748493819397838173807387a184a1987143719731403184a084909180983043a791748173a073807387a1a471a37143717031) = box27686_0_gram455_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x87418490984084a7a48771948193978391838173807387a1408184718741903184909180984091748493819397838173807387a184a1987143719731403184a084909180983043a791748173a073807387a1a471a37143717031 box27686_0_gram455_run0_eq (box27686_0_gram455_run32_eq)

def box27686_0_gram455 : Tree 12 := .close 45 0x87418490984084a7a48771948193978391838173807387a1408184718741903184909180984091748493819397838173807387a184a1987143719731403184a084909180983043a791748173a073807387a1a471a37143717031
private theorem box27686_0_gram455_checked : box27686_0_gram455.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram454_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram455_run (by decide +kernel)

private def box27686_0_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram454_right.bind (run row27686Orientation.signs 12 0x213032102130321053717651213032108173217387a175a1))).map Grid.toRows)
private def box27686_0_gram456_run0 : Option (Grid 12) := box27686_0_gram456_run0Rows.map Grid.ofRows
private theorem box27686_0_gram456_run0_eq : (box27686_0_gram454_right.bind (run row27686Orientation.signs 12 0x213032102130321053717651213032108173217387a175a1)) = box27686_0_gram456_run0 := by decide +kernel

private theorem box27686_0_gram456_run : box27686_0_gram454_right.bind (run row27686Orientation.signs 12 0x213032102130321053717651213032108173217387a175a1) = box27686_0_gram456_run0 :=
  box27686_0_gram456_run0_eq

private def box27686_0_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram456_run0 0 0 1 10 (73098229017056) false).map Grid.toRows)
private def box27686_0_gram456_left : Option (Grid 12) := box27686_0_gram456_leftRows.map Grid.ofRows
private theorem box27686_0_gram456_left_eq : splitChild? row27686Orientation.signs box27686_0_gram456_run0 0 0 1 10 (73098229017056) false = box27686_0_gram456_left := by decide +kernel

private def box27686_0_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram456_run0 0 0 1 10 (73098229017056) true).map Grid.toRows)
private def box27686_0_gram456_right : Option (Grid 12) := box27686_0_gram456_rightRows.map Grid.ofRows
private theorem box27686_0_gram456_right_eq : splitChild? row27686Orientation.signs box27686_0_gram456_run0 0 0 1 10 (73098229017056) true = box27686_0_gram456_right := by decide +kernel

private def box27686_0_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram456_left.bind (run row27686Orientation.signs 24 0x82658673827352735263762163a886a561a5a6858573a6537653635287a185715371632052738173607287a175a1a371))).map Grid.toRows)
private def box27686_0_gram457_run0 : Option (Grid 12) := box27686_0_gram457_run0Rows.map Grid.ofRows
private theorem box27686_0_gram457_run0_eq : (box27686_0_gram456_left.bind (run row27686Orientation.signs 24 0x82658673827352735263762163a886a561a5a6858573a6537653635287a185715371632052738173607287a175a1a371)) = box27686_0_gram457_run0 := by decide +kernel

private theorem box27686_0_gram457_run : box27686_0_gram456_left.bind (run row27686Orientation.signs 24 0x82658673827352735263762163a886a561a5a6858573a6537653635287a185715371632052738173607287a175a1a371) = box27686_0_gram457_run0 :=
  box27686_0_gram457_run0_eq

def box27686_0_gram457 : Tree 12 := .close 24 0x82658673827352735263762163a886a561a5a6858573a6537653635287a185715371632052738173607287a175a1a371
private theorem box27686_0_gram457_checked : box27686_0_gram457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram456_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram457_run (by decide +kernel)

private def box27686_0_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram456_right.bind (run row27686Orientation.signs 31 0x8265857382735263856287a18671762163a886a561a5a68582658573827352738173a65386537653635287a185715371632052738173607287a175a1a371))).map Grid.toRows)
private def box27686_0_gram458_run0 : Option (Grid 12) := box27686_0_gram458_run0Rows.map Grid.ofRows
private theorem box27686_0_gram458_run0_eq : (box27686_0_gram456_right.bind (run row27686Orientation.signs 31 0x8265857382735263856287a18671762163a886a561a5a68582658573827352738173a65386537653635287a185715371632052738173607287a175a1a371)) = box27686_0_gram458_run0 := by decide +kernel

private theorem box27686_0_gram458_run : box27686_0_gram456_right.bind (run row27686Orientation.signs 31 0x8265857382735263856287a18671762163a886a561a5a68582658573827352738173a65386537653635287a185715371632052738173607287a175a1a371) = box27686_0_gram458_run0 :=
  box27686_0_gram458_run0_eq

def box27686_0_gram458 : Tree 12 := .close 31 0x8265857382735263856287a18671762163a886a561a5a68582658573827352738173a65386537653635287a185715371632052738173607287a175a1a371
private theorem box27686_0_gram458_checked : box27686_0_gram458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram456_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram458_run (by decide +kernel)

def box27686_0_gram456 : Tree 12 := .split 12 0x213032102130321053717651213032108173217387a175a1 1 10 (73098229017056) box27686_0_gram457 box27686_0_gram458
private theorem box27686_0_gram456_checked : box27686_0_gram456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram454_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram456_run box27686_0_gram456_left_eq box27686_0_gram456_right_eq box27686_0_gram457_checked box27686_0_gram458_checked

def box27686_0_gram454 : Tree 12 := .split 5 0x97833270983080737031 1 7 (-25507548262540) box27686_0_gram455 box27686_0_gram456
private theorem box27686_0_gram454_checked : box27686_0_gram454.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram453_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram454_run box27686_0_gram454_left_eq box27686_0_gram454_right_eq box27686_0_gram455_checked box27686_0_gram456_checked

private def box27686_0_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram453_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_0_gram459_run0 : Option (Grid 12) := box27686_0_gram459_run0Rows.map Grid.ofRows
private theorem box27686_0_gram459_run0_eq : (box27686_0_gram453_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_0_gram459_run0 := by decide +kernel

private theorem box27686_0_gram459_run : box27686_0_gram453_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_0_gram459_run0 :=
  box27686_0_gram459_run0_eq

private def box27686_0_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram459_run0 0 0 1 7 (-25507548262540) false).map Grid.toRows)
private def box27686_0_gram459_left : Option (Grid 12) := box27686_0_gram459_leftRows.map Grid.ofRows
private theorem box27686_0_gram459_left_eq : splitChild? row27686Orientation.signs box27686_0_gram459_run0 0 0 1 7 (-25507548262540) false = box27686_0_gram459_left := by decide +kernel

private def box27686_0_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram459_run0 0 0 1 7 (-25507548262540) true).map Grid.toRows)
private def box27686_0_gram459_right : Option (Grid 12) := box27686_0_gram459_rightRows.map Grid.ofRows
private theorem box27686_0_gram459_right_eq : splitChild? row27686Orientation.signs box27686_0_gram459_run0 0 0 1 7 (-25507548262540) true = box27686_0_gram459_right := by decide +kernel

private def box27686_0_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram459_left.bind (run row27686Orientation.signs 32 0x409884a7a487807387a1408198718471974187419031849098409174819397839183817380739843914387a184a14371403184a08490983084a743a78173a0738073a471a37143717031))).map Grid.toRows)
private def box27686_0_gram460_run0 : Option (Grid 12) := box27686_0_gram460_run0Rows.map Grid.ofRows
private theorem box27686_0_gram460_run0_eq : (box27686_0_gram459_left.bind (run row27686Orientation.signs 32 0x409884a7a487807387a1408198718471974187419031849098409174819397839183817380739843914387a184a14371403184a08490983084a743a78173a0738073a471a37143717031)) = box27686_0_gram460_run0 := by decide +kernel

private def box27686_0_gram460_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram460_run0.bind (run row27686Orientation.signs 5 0x409884a7a487807387a1))).map Grid.toRows)
private def box27686_0_gram460_run32 : Option (Grid 12) := box27686_0_gram460_run32Rows.map Grid.ofRows
private theorem box27686_0_gram460_run32_eq : (box27686_0_gram460_run0.bind (run row27686Orientation.signs 5 0x409884a7a487807387a1)) = box27686_0_gram460_run32 := by decide +kernel

private theorem box27686_0_gram460_run : box27686_0_gram459_left.bind (run row27686Orientation.signs 37 0x409884a7a487807387a1408198718471974187419031849098409174819397839183817380739843914387a184a14371403184a08490983084a743a78173a0738073a471a37143717031) = box27686_0_gram460_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x409884a7a487807387a1408198718471974187419031849098409174819397839183817380739843914387a184a14371403184a08490983084a743a78173a0738073a471a37143717031 box27686_0_gram460_run0_eq (box27686_0_gram460_run32_eq)

def box27686_0_gram460 : Tree 12 := .close 37 0x409884a7a487807387a1408198718471974187419031849098409174819397839183817380739843914387a184a14371403184a08490983084a743a78173a0738073a471a37143717031
private theorem box27686_0_gram460_checked : box27686_0_gram460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram459_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram460_run (by decide +kernel)

private def box27686_0_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram459_right.bind (run row27686Orientation.signs 4 0x8173217332707031))).map Grid.toRows)
private def box27686_0_gram461_run0 : Option (Grid 12) := box27686_0_gram461_run0Rows.map Grid.ofRows
private theorem box27686_0_gram461_run0_eq : (box27686_0_gram459_right.bind (run row27686Orientation.signs 4 0x8173217332707031)) = box27686_0_gram461_run0 := by decide +kernel

private theorem box27686_0_gram461_run : box27686_0_gram459_right.bind (run row27686Orientation.signs 4 0x8173217332707031) = box27686_0_gram461_run0 :=
  box27686_0_gram461_run0_eq

private def box27686_0_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram461_run0 0 0 1 10 (73098229017056) false).map Grid.toRows)
private def box27686_0_gram461_left : Option (Grid 12) := box27686_0_gram461_leftRows.map Grid.ofRows
private theorem box27686_0_gram461_left_eq : splitChild? row27686Orientation.signs box27686_0_gram461_run0 0 0 1 10 (73098229017056) false = box27686_0_gram461_left := by decide +kernel

private def box27686_0_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram461_run0 0 0 1 10 (73098229017056) true).map Grid.toRows)
private def box27686_0_gram461_right : Option (Grid 12) := box27686_0_gram461_rightRows.map Grid.ofRows
private theorem box27686_0_gram461_right_eq : splitChild? row27686Orientation.signs box27686_0_gram461_run0 0 0 1 10 (73098229017056) true = box27686_0_gram461_right := by decide +kernel

private def box27686_0_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram461_left.bind (run row27686Orientation.signs 32 0x7653408185716451954161a5a6859783918385739840864063209143607287a184a16451405185715471849084a743a781738073507387a175a1a471a371a271))).map Grid.toRows)
private def box27686_0_gram462_run0 : Option (Grid 12) := box27686_0_gram462_run0Rows.map Grid.ofRows
private theorem box27686_0_gram462_run0_eq : (box27686_0_gram461_left.bind (run row27686Orientation.signs 32 0x7653408185716451954161a5a6859783918385739840864063209143607287a184a16451405185715471849084a743a781738073507387a175a1a471a371a271)) = box27686_0_gram462_run0 := by decide +kernel

private theorem box27686_0_gram462_run : box27686_0_gram461_left.bind (run row27686Orientation.signs 32 0x7653408185716451954161a5a6859783918385739840864063209143607287a184a16451405185715471849084a743a781738073507387a175a1a471a371a271) = box27686_0_gram462_run0 :=
  box27686_0_gram462_run0_eq

private def box27686_0_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram462_run0 0 0 3 7 (100640401788700) false).map Grid.toRows)
private def box27686_0_gram462_left : Option (Grid 12) := box27686_0_gram462_leftRows.map Grid.ofRows
private theorem box27686_0_gram462_left_eq : splitChild? row27686Orientation.signs box27686_0_gram462_run0 0 0 3 7 (100640401788700) false = box27686_0_gram462_left := by decide +kernel

private def box27686_0_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram462_run0 0 0 3 7 (100640401788700) true).map Grid.toRows)
private def box27686_0_gram462_right : Option (Grid 12) := box27686_0_gram462_rightRows.map Grid.ofRows
private theorem box27686_0_gram462_right_eq : splitChild? row27686Orientation.signs box27686_0_gram462_run0 0 0 3 7 (100640401788700) true = box27686_0_gram462_right := by decide +kernel

private def box27686_0_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram462_left.bind (run row27686Orientation.signs 24 0x856286717621218061a5826585738273527381738073a653635287a18571327063205273817321736072a37153717031))).map Grid.toRows)
private def box27686_0_gram463_run0 : Option (Grid 12) := box27686_0_gram463_run0Rows.map Grid.ofRows
private theorem box27686_0_gram463_run0_eq : (box27686_0_gram462_left.bind (run row27686Orientation.signs 24 0x856286717621218061a5826585738273527381738073a653635287a18571327063205273817321736072a37153717031)) = box27686_0_gram463_run0 := by decide +kernel

private theorem box27686_0_gram463_run : box27686_0_gram462_left.bind (run row27686Orientation.signs 24 0x856286717621218061a5826585738273527381738073a653635287a18571327063205273817321736072a37153717031) = box27686_0_gram463_run0 :=
  box27686_0_gram463_run0_eq

def box27686_0_gram463 : Tree 12 := .close 24 0x856286717621218061a5826585738273527381738073a653635287a18571327063205273817321736072a37153717031
private theorem box27686_0_gram463_checked : box27686_0_gram463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram462_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram463_run (by decide +kernel)

private def box27686_0_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram462_right.bind (run row27686Orientation.signs 32 0x826585738562867176212180762086b960a996b88265827352739672615287a192a0218032709840864061a5a68576858265a974a98385738273527381732173a07380739753a0726072a37153717031))).map Grid.toRows)
private def box27686_0_gram464_run0 : Option (Grid 12) := box27686_0_gram464_run0Rows.map Grid.ofRows
private theorem box27686_0_gram464_run0_eq : (box27686_0_gram462_right.bind (run row27686Orientation.signs 32 0x826585738562867176212180762086b960a996b88265827352739672615287a192a0218032709840864061a5a68576858265a974a98385738273527381732173a07380739753a0726072a37153717031)) = box27686_0_gram464_run0 := by decide +kernel

private def box27686_0_gram464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram464_run0.bind (run row27686Orientation.signs 8 0x826585738562867176212180762086b9))).map Grid.toRows)
private def box27686_0_gram464_run32 : Option (Grid 12) := box27686_0_gram464_run32Rows.map Grid.ofRows
private theorem box27686_0_gram464_run32_eq : (box27686_0_gram464_run0.bind (run row27686Orientation.signs 8 0x826585738562867176212180762086b9)) = box27686_0_gram464_run32 := by decide +kernel

private theorem box27686_0_gram464_run : box27686_0_gram462_right.bind (run row27686Orientation.signs 40 0x826585738562867176212180762086b960a996b88265827352739672615287a192a0218032709840864061a5a68576858265a974a98385738273527381732173a07380739753a0726072a37153717031) = box27686_0_gram464_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x826585738562867176212180762086b960a996b88265827352739672615287a192a0218032709840864061a5a68576858265a974a98385738273527381732173a07380739753a0726072a37153717031 box27686_0_gram464_run0_eq (box27686_0_gram464_run32_eq)

def box27686_0_gram464 : Tree 12 := .close 40 0x826585738562867176212180762086b960a996b88265827352739672615287a192a0218032709840864061a5a68576858265a974a98385738273527381732173a07380739753a0726072a37153717031
private theorem box27686_0_gram464_checked : box27686_0_gram464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram462_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram464_run (by decide +kernel)

def box27686_0_gram462 : Tree 12 := .split 32 0x7653408185716451954161a5a6859783918385739840864063209143607287a184a16451405185715471849084a743a781738073507387a175a1a471a371a271 3 7 (100640401788700) box27686_0_gram463 box27686_0_gram464
private theorem box27686_0_gram462_checked : box27686_0_gram462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram461_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram462_run box27686_0_gram462_left_eq box27686_0_gram462_right_eq box27686_0_gram463_checked box27686_0_gram464_checked

private def box27686_0_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram461_right.bind (run row27686Orientation.signs 12 0x76538490983063208073607284a184a787a175a154a1a471))).map Grid.toRows)
private def box27686_0_gram465_run0 : Option (Grid 12) := box27686_0_gram465_run0Rows.map Grid.ofRows
private theorem box27686_0_gram465_run0_eq : (box27686_0_gram461_right.bind (run row27686Orientation.signs 12 0x76538490983063208073607284a184a787a175a154a1a471)) = box27686_0_gram465_run0 := by decide +kernel

private theorem box27686_0_gram465_run : box27686_0_gram461_right.bind (run row27686Orientation.signs 12 0x76538490983063208073607284a184a787a175a154a1a471) = box27686_0_gram465_run0 :=
  box27686_0_gram465_run0_eq

private def box27686_0_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram465_run0 0 0 3 7 (100640401788700) false).map Grid.toRows)
private def box27686_0_gram465_left : Option (Grid 12) := box27686_0_gram465_leftRows.map Grid.ofRows
private theorem box27686_0_gram465_left_eq : splitChild? row27686Orientation.signs box27686_0_gram465_run0 0 0 3 7 (100640401788700) false = box27686_0_gram465_left := by decide +kernel

private def box27686_0_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram465_run0 0 0 3 7 (100640401788700) true).map Grid.toRows)
private def box27686_0_gram465_right : Option (Grid 12) := box27686_0_gram465_rightRows.map Grid.ofRows
private theorem box27686_0_gram465_right_eq : splitChild? row27686Orientation.signs box27686_0_gram465_run0 0 0 3 7 (100640401788700) true = box27686_0_gram465_right := by decide +kernel

private def box27686_0_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram465_left.bind (run row27686Orientation.signs 31 0x826586735263856263528621762163a886a561a5a685826585738273527381732173a6537653635287a1857132706320527381736072a371537170313270))).map Grid.toRows)
private def box27686_0_gram466_run0 : Option (Grid 12) := box27686_0_gram466_run0Rows.map Grid.ofRows
private theorem box27686_0_gram466_run0_eq : (box27686_0_gram465_left.bind (run row27686Orientation.signs 31 0x826586735263856263528621762163a886a561a5a685826585738273527381732173a6537653635287a1857132706320527381736072a371537170313270)) = box27686_0_gram466_run0 := by decide +kernel

private theorem box27686_0_gram466_run : box27686_0_gram465_left.bind (run row27686Orientation.signs 31 0x826586735263856263528621762163a886a561a5a685826585738273527381732173a6537653635287a1857132706320527381736072a371537170313270) = box27686_0_gram466_run0 :=
  box27686_0_gram466_run0_eq

def box27686_0_gram466 : Tree 12 := .close 31 0x826586735263856263528621762163a886a561a5a685826585738273527381732173a6537653635287a1857132706320527381736072a371537170313270
private theorem box27686_0_gram466_checked : box27686_0_gram466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram465_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram466_run (by decide +kernel)

private def box27686_0_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram465_right.bind (run row27686Orientation.signs 32 0x82655263856286717621762086b960a996b863a886a561a5a68582658273a6539672635292a0984086406320a9749783527380736453a072607287a184a185716371a2714051503132709840a983857381732173a0735073a371537143717031))).map Grid.toRows)
private def box27686_0_gram467_run0 : Option (Grid 12) := box27686_0_gram467_run0Rows.map Grid.ofRows
private theorem box27686_0_gram467_run0_eq : (box27686_0_gram465_right.bind (run row27686Orientation.signs 32 0x82655263856286717621762086b960a996b863a886a561a5a68582658273a6539672635292a0984086406320a9749783527380736453a072607287a184a185716371a2714051503132709840a983857381732173a0735073a371537143717031)) = box27686_0_gram467_run0 := by decide +kernel

private def box27686_0_gram467_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram467_run0.bind (run row27686Orientation.signs 16 0x82655263856286717621762086b960a996b863a886a561a5a68582658273a653))).map Grid.toRows)
private def box27686_0_gram467_run32 : Option (Grid 12) := box27686_0_gram467_run32Rows.map Grid.ofRows
private theorem box27686_0_gram467_run32_eq : (box27686_0_gram467_run0.bind (run row27686Orientation.signs 16 0x82655263856286717621762086b960a996b863a886a561a5a68582658273a653)) = box27686_0_gram467_run32 := by decide +kernel

private theorem box27686_0_gram467_run : box27686_0_gram465_right.bind (run row27686Orientation.signs 48 0x82655263856286717621762086b960a996b863a886a561a5a68582658273a6539672635292a0984086406320a9749783527380736453a072607287a184a185716371a2714051503132709840a983857381732173a0735073a371537143717031) = box27686_0_gram467_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x82655263856286717621762086b960a996b863a886a561a5a68582658273a6539672635292a0984086406320a9749783527380736453a072607287a184a185716371a2714051503132709840a983857381732173a0735073a371537143717031 box27686_0_gram467_run0_eq (box27686_0_gram467_run32_eq)

def box27686_0_gram467 : Tree 12 := .close 48 0x82655263856286717621762086b960a996b863a886a561a5a68582658273a6539672635292a0984086406320a9749783527380736453a072607287a184a185716371a2714051503132709840a983857381732173a0735073a371537143717031
private theorem box27686_0_gram467_checked : box27686_0_gram467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram465_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram467_run (by decide +kernel)

def box27686_0_gram465 : Tree 12 := .split 12 0x76538490983063208073607284a184a787a175a154a1a471 3 7 (100640401788700) box27686_0_gram466 box27686_0_gram467
private theorem box27686_0_gram465_checked : box27686_0_gram465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram461_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram465_run box27686_0_gram465_left_eq box27686_0_gram465_right_eq box27686_0_gram466_checked box27686_0_gram467_checked

def box27686_0_gram461 : Tree 12 := .split 4 0x8173217332707031 1 10 (73098229017056) box27686_0_gram462 box27686_0_gram465
private theorem box27686_0_gram461_checked : box27686_0_gram461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram459_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram461_run box27686_0_gram461_left_eq box27686_0_gram461_right_eq box27686_0_gram462_checked box27686_0_gram465_checked

def box27686_0_gram459 : Tree 12 := .split 1 0x9230 1 7 (-25507548262540) box27686_0_gram460 box27686_0_gram461
private theorem box27686_0_gram459_checked : box27686_0_gram459.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram453_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram459_run box27686_0_gram459_left_eq box27686_0_gram459_right_eq box27686_0_gram460_checked box27686_0_gram461_checked

def box27686_0_gram453 : Tree 12 := .split 1 0x87a1 3 7 (94562037123801) box27686_0_gram454 box27686_0_gram459
theorem box27686_0_gram453_checked : box27686_0_gram453.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram452_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram453_run box27686_0_gram453_left_eq box27686_0_gram453_right_eq box27686_0_gram454_checked box27686_0_gram459_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
