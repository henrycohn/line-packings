module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram778_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_14_gram779_run0 : Option (Grid 12) := box27686_14_gram779_run0Rows.map Grid.ofRows
private theorem box27686_14_gram779_run0_eq : (box27686_14_gram778_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_14_gram779_run0 := by decide +kernel

private theorem box27686_14_gram779_run : box27686_14_gram778_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_14_gram779_run0 :=
  box27686_14_gram779_run0_eq

private def box27686_14_gram779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram779_run0 0 0 1 10 (90676120585678) false).map Grid.toRows)
private def box27686_14_gram779_left : Option (Grid 12) := box27686_14_gram779_leftRows.map Grid.ofRows
private theorem box27686_14_gram779_left_eq : splitChild? row27686Orientation.signs box27686_14_gram779_run0 0 0 1 10 (90676120585678) false = box27686_14_gram779_left := by decide +kernel

private def box27686_14_gram779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram779_run0 0 0 1 10 (90676120585678) true).map Grid.toRows)
private def box27686_14_gram779_right : Option (Grid 12) := box27686_14_gram779_rightRows.map Grid.ofRows
private theorem box27686_14_gram779_right_eq : splitChild? row27686Orientation.signs box27686_14_gram779_run0 0 0 1 10 (90676120585678) true = box27686_14_gram779_right := by decide +kernel

private def box27686_14_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram779_left.bind (run row27686Orientation.signs 32 0x91849174817497839183817387a18471874184909840718481748173807387a184a14081873184a0849098408193a081408184a084909180917497838173807387a1a08198308173a073807387a1a471a371))).map Grid.toRows)
private def box27686_14_gram780_run0 : Option (Grid 12) := box27686_14_gram780_run0Rows.map Grid.ofRows
private theorem box27686_14_gram780_run0_eq : (box27686_14_gram779_left.bind (run row27686Orientation.signs 32 0x91849174817497839183817387a18471874184909840718481748173807387a184a14081873184a0849098408193a081408184a084909180917497838173807387a1a08198308173a073807387a1a471a371)) = box27686_14_gram780_run0 := by decide +kernel

private def box27686_14_gram780_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram780_run0.bind (run row27686Orientation.signs 9 0x91849174817497839183817387a184718741))).map Grid.toRows)
private def box27686_14_gram780_run32 : Option (Grid 12) := box27686_14_gram780_run32Rows.map Grid.ofRows
private theorem box27686_14_gram780_run32_eq : (box27686_14_gram780_run0.bind (run row27686Orientation.signs 9 0x91849174817497839183817387a184718741)) = box27686_14_gram780_run32 := by decide +kernel

private theorem box27686_14_gram780_run : box27686_14_gram779_left.bind (run row27686Orientation.signs 41 0x91849174817497839183817387a18471874184909840718481748173807387a184a14081873184a0849098408193a081408184a084909180917497838173807387a1a08198308173a073807387a1a471a371) = box27686_14_gram780_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x91849174817497839183817387a18471874184909840718481748173807387a184a14081873184a0849098408193a081408184a084909180917497838173807387a1a08198308173a073807387a1a471a371 box27686_14_gram780_run0_eq (box27686_14_gram780_run32_eq)

def box27686_14_gram780 : Tree 12 := .close 41 0x91849174817497839183817387a18471874184909840718481748173807387a184a14081873184a0849098408193a081408184a084909180917497838173807387a1a08198308173a073807387a1a471a371
private theorem box27686_14_gram780_checked : box27686_14_gram780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram779_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram780_run (by decide +kernel)

private def box27686_14_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram779_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_14_gram781_run0 : Option (Grid 12) := box27686_14_gram781_run0Rows.map Grid.ofRows
private theorem box27686_14_gram781_run0_eq : (box27686_14_gram779_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_14_gram781_run0 := by decide +kernel

private theorem box27686_14_gram781_run : box27686_14_gram779_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_14_gram781_run0 :=
  box27686_14_gram781_run0_eq

private def box27686_14_gram781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram781_run0 0 0 3 7 (98866445962621) false).map Grid.toRows)
private def box27686_14_gram781_left : Option (Grid 12) := box27686_14_gram781_leftRows.map Grid.ofRows
private theorem box27686_14_gram781_left_eq : splitChild? row27686Orientation.signs box27686_14_gram781_run0 0 0 3 7 (98866445962621) false = box27686_14_gram781_left := by decide +kernel

private def box27686_14_gram781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram781_run0 0 0 3 7 (98866445962621) true).map Grid.toRows)
private def box27686_14_gram781_right : Option (Grid 12) := box27686_14_gram781_rightRows.map Grid.ofRows
private theorem box27686_14_gram781_right_eq : splitChild? row27686Orientation.signs box27686_14_gram781_run0 0 0 3 7 (98866445962621) true = box27686_14_gram781_right := by decide +kernel

private def box27686_14_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram781_left.bind (run row27686Orientation.signs 32 0x81948174917387a197819871847197318490984084a7a487a187719491748193978391838173807387a14081a47184718731903180317031849071948193917398719731903191749783807387a1873181939173917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_14_gram782_run0 : Option (Grid 12) := box27686_14_gram782_run0Rows.map Grid.ofRows
private theorem box27686_14_gram782_run0_eq : (box27686_14_gram781_left.bind (run row27686Orientation.signs 32 0x81948174917387a197819871847197318490984084a7a487a187719491748193978391838173807387a14081a47184718731903180317031849071948193917398719731903191749783807387a1873181939173917497839830807387a187a3a3717031)) = box27686_14_gram782_run0 := by decide +kernel

private def box27686_14_gram782_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram782_run0.bind (run row27686Orientation.signs 18 0x81948174917387a197819871847197318490984084a7a487a18771949174819397839183))).map Grid.toRows)
private def box27686_14_gram782_run32 : Option (Grid 12) := box27686_14_gram782_run32Rows.map Grid.ofRows
private theorem box27686_14_gram782_run32_eq : (box27686_14_gram782_run0.bind (run row27686Orientation.signs 18 0x81948174917387a197819871847197318490984084a7a487a18771949174819397839183)) = box27686_14_gram782_run32 := by decide +kernel

private theorem box27686_14_gram782_run : box27686_14_gram781_left.bind (run row27686Orientation.signs 50 0x81948174917387a197819871847197318490984084a7a487a187719491748193978391838173807387a14081a47184718731903180317031849071948193917398719731903191749783807387a1873181939173917497839830807387a187a3a3717031) = box27686_14_gram782_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x81948174917387a197819871847197318490984084a7a487a187719491748193978391838173807387a14081a47184718731903180317031849071948193917398719731903191749783807387a1873181939173917497839830807387a187a3a3717031 box27686_14_gram782_run0_eq (box27686_14_gram782_run32_eq)

def box27686_14_gram782 : Tree 12 := .close 50 0x81948174917387a197819871847197318490984084a7a487a187719491748193978391838173807387a14081a47184718731903180317031849071948193917398719731903191749783807387a1873181939173917497839830807387a187a3a3717031
private theorem box27686_14_gram782_checked : box27686_14_gram782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram781_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram782_run (by decide +kernel)

private def box27686_14_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram781_right.bind (run row27686Orientation.signs 5 0xa051a941507391434371))).map Grid.toRows)
private def box27686_14_gram783_run0 : Option (Grid 12) := box27686_14_gram783_run0Rows.map Grid.ofRows
private theorem box27686_14_gram783_run0_eq : (box27686_14_gram781_right.bind (run row27686Orientation.signs 5 0xa051a941507391434371)) = box27686_14_gram783_run0 := by decide +kernel

private theorem box27686_14_gram783_run : box27686_14_gram781_right.bind (run row27686Orientation.signs 5 0xa051a941507391434371) = box27686_14_gram783_run0 :=
  box27686_14_gram783_run0_eq

private def box27686_14_gram783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram783_run0 0 0 1 7 (-55911361029230) false).map Grid.toRows)
private def box27686_14_gram783_left : Option (Grid 12) := box27686_14_gram783_leftRows.map Grid.ofRows
private theorem box27686_14_gram783_left_eq : splitChild? row27686Orientation.signs box27686_14_gram783_run0 0 0 1 7 (-55911361029230) false = box27686_14_gram783_left := by decide +kernel

private def box27686_14_gram783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram783_run0 0 0 1 7 (-55911361029230) true).map Grid.toRows)
private def box27686_14_gram783_right : Option (Grid 12) := box27686_14_gram783_rightRows.map Grid.ofRows
private theorem box27686_14_gram783_right_eq : splitChild? row27686Orientation.signs box27686_14_gram783_run0 0 0 1 7 (-55911361029230) true = box27686_14_gram783_right := by decide +kernel

private def box27686_14_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram783_left.bind (run row27686Orientation.signs 25 0x8194917481939783917387a184a08490917497838173807387a1403198a0a940983087a3a0738073a471a371437187317031))).map Grid.toRows)
private def box27686_14_gram784_run0 : Option (Grid 12) := box27686_14_gram784_run0Rows.map Grid.ofRows
private theorem box27686_14_gram784_run0_eq : (box27686_14_gram783_left.bind (run row27686Orientation.signs 25 0x8194917481939783917387a184a08490917497838173807387a1403198a0a940983087a3a0738073a471a371437187317031)) = box27686_14_gram784_run0 := by decide +kernel

private theorem box27686_14_gram784_run : box27686_14_gram783_left.bind (run row27686Orientation.signs 25 0x8194917481939783917387a184a08490917497838173807387a1403198a0a940983087a3a0738073a471a371437187317031) = box27686_14_gram784_run0 :=
  box27686_14_gram784_run0_eq

def box27686_14_gram784 : Tree 12 := .close 25 0x8194917481939783917387a184a08490917497838173807387a1403198a0a940983087a3a0738073a471a371437187317031
private theorem box27686_14_gram784_checked : box27686_14_gram784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram783_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram784_run (by decide +kernel)

private def box27686_14_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram783_right.bind (run row27686Orientation.signs 32 0x216561b2b182b281827152712180b19882a7b1977194917481939783918382738173807387a1b78187319840b184917481939783b18387a140818471973190319174b79397838173807387a187318490b398819398409174978398a084a0807387a14031a94084a787a3a073914375a1a471a371437187317031))).map Grid.toRows)
private def box27686_14_gram785_run0 : Option (Grid 12) := box27686_14_gram785_run0Rows.map Grid.ofRows
private theorem box27686_14_gram785_run0_eq : (box27686_14_gram783_right.bind (run row27686Orientation.signs 32 0x216561b2b182b281827152712180b19882a7b1977194917481939783918382738173807387a1b78187319840b184917481939783b18387a140818471973190319174b79397838173807387a187318490b398819398409174978398a084a0807387a14031a94084a787a3a073914375a1a471a371437187317031)) = box27686_14_gram785_run0 := by decide +kernel

private def box27686_14_gram785_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram785_run0.bind (run row27686Orientation.signs 29 0x216561b2b182b281827152712180b19882a7b1977194917481939783918382738173807387a1b78187319840b184917481939783b18387a14081))).map Grid.toRows)
private def box27686_14_gram785_run32 : Option (Grid 12) := box27686_14_gram785_run32Rows.map Grid.ofRows
private theorem box27686_14_gram785_run32_eq : (box27686_14_gram785_run0.bind (run row27686Orientation.signs 29 0x216561b2b182b281827152712180b19882a7b1977194917481939783918382738173807387a1b78187319840b184917481939783b18387a14081)) = box27686_14_gram785_run32 := by decide +kernel

private theorem box27686_14_gram785_run : box27686_14_gram783_right.bind (run row27686Orientation.signs 61 0x216561b2b182b281827152712180b19882a7b1977194917481939783918382738173807387a1b78187319840b184917481939783b18387a140818471973190319174b79397838173807387a187318490b398819398409174978398a084a0807387a14031a94084a787a3a073914375a1a471a371437187317031) = box27686_14_gram785_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x216561b2b182b281827152712180b19882a7b1977194917481939783918382738173807387a1b78187319840b184917481939783b18387a140818471973190319174b79397838173807387a187318490b398819398409174978398a084a0807387a14031a94084a787a3a073914375a1a471a371437187317031 box27686_14_gram785_run0_eq (box27686_14_gram785_run32_eq)

def box27686_14_gram785 : Tree 12 := .close 61 0x216561b2b182b281827152712180b19882a7b1977194917481939783918382738173807387a1b78187319840b184917481939783b18387a140818471973190319174b79397838173807387a187318490b398819398409174978398a084a0807387a14031a94084a787a3a073914375a1a471a371437187317031
private theorem box27686_14_gram785_checked : box27686_14_gram785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram783_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram785_run (by decide +kernel)

def box27686_14_gram783 : Tree 12 := .split 5 0xa051a941507391434371 1 7 (-55911361029230) box27686_14_gram784 box27686_14_gram785
private theorem box27686_14_gram783_checked : box27686_14_gram783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram781_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram783_run box27686_14_gram783_left_eq box27686_14_gram783_right_eq box27686_14_gram784_checked box27686_14_gram785_checked

def box27686_14_gram781 : Tree 12 := .split 1 0x75a1 3 7 (98866445962621) box27686_14_gram782 box27686_14_gram783
private theorem box27686_14_gram781_checked : box27686_14_gram781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram779_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram781_run box27686_14_gram781_left_eq box27686_14_gram781_right_eq box27686_14_gram782_checked box27686_14_gram783_checked

def box27686_14_gram779 : Tree 12 := .split 2 0x84717031 1 10 (90676120585678) box27686_14_gram780 box27686_14_gram781
theorem box27686_14_gram779_checked : box27686_14_gram779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram778_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram779_run box27686_14_gram779_left_eq box27686_14_gram779_right_eq box27686_14_gram780_checked box27686_14_gram781_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
