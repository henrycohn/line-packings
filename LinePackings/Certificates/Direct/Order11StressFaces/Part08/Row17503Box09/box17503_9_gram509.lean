module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_9_gram509_run : box17503_9_gram483_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram483_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram483_right

private def box17503_9_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram483_right 0 0 1 8 (52178918559892) false).map Grid.toRows)
private def box17503_9_gram509_left : Option (Grid 11) := box17503_9_gram509_leftRows.map Grid.ofRows
private theorem box17503_9_gram509_left_eq : splitChild? row17503Orientation.signs box17503_9_gram483_right 0 0 1 8 (52178918559892) false = box17503_9_gram509_left := by decide +kernel

private def box17503_9_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram483_right 0 0 1 8 (52178918559892) true).map Grid.toRows)
private def box17503_9_gram509_right : Option (Grid 11) := box17503_9_gram509_rightRows.map Grid.ofRows
private theorem box17503_9_gram509_right_eq : splitChild? row17503Orientation.signs box17503_9_gram483_right 0 0 1 8 (52178918559892) true = box17503_9_gram509_right := by decide +kernel

private def box17503_9_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram509_left.bind (run row17503Orientation.signs 2 0x43818731))).map Grid.toRows)
private def box17503_9_gram510_run0 : Option (Grid 11) := box17503_9_gram510_run0Rows.map Grid.ofRows
private theorem box17503_9_gram510_run0_eq : (box17503_9_gram509_left.bind (run row17503Orientation.signs 2 0x43818731)) = box17503_9_gram510_run0 := by decide +kernel

private theorem box17503_9_gram510_run : box17503_9_gram509_left.bind (run row17503Orientation.signs 2 0x43818731) = box17503_9_gram510_run0 :=
  box17503_9_gram510_run0_eq

private def box17503_9_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram510_run0 0 0 1 10 (123071375937892) false).map Grid.toRows)
private def box17503_9_gram510_left : Option (Grid 11) := box17503_9_gram510_leftRows.map Grid.ofRows
private theorem box17503_9_gram510_left_eq : splitChild? row17503Orientation.signs box17503_9_gram510_run0 0 0 1 10 (123071375937892) false = box17503_9_gram510_left := by decide +kernel

private def box17503_9_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram510_run0 0 0 1 10 (123071375937892) true).map Grid.toRows)
private def box17503_9_gram510_right : Option (Grid 11) := box17503_9_gram510_rightRows.map Grid.ofRows
private theorem box17503_9_gram510_right_eq : splitChild? row17503Orientation.signs box17503_9_gram510_run0 0 0 1 10 (123071375937892) true = box17503_9_gram510_right := by decide +kernel

private def box17503_9_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram510_left.bind (run row17503Orientation.signs 3 0xa18787a1a871))).map Grid.toRows)
private def box17503_9_gram511_run0 : Option (Grid 11) := box17503_9_gram511_run0Rows.map Grid.ofRows
private theorem box17503_9_gram511_run0_eq : (box17503_9_gram510_left.bind (run row17503Orientation.signs 3 0xa18787a1a871)) = box17503_9_gram511_run0 := by decide +kernel

private theorem box17503_9_gram511_run : box17503_9_gram510_left.bind (run row17503Orientation.signs 3 0xa18787a1a871) = box17503_9_gram511_run0 :=
  box17503_9_gram511_run0_eq

def box17503_9_gram511 : Tree 11 := .close 3 0xa18787a1a871
private theorem box17503_9_gram511_checked : box17503_9_gram511.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram510_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram511_run (by decide +kernel)

private def box17503_9_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram510_right.bind (run row17503Orientation.signs 8 0xa852a2918291a92192a082a021a0a940a92021a9a28591849084906292a18431403184a082a0a980213043103210a28591849084608443818671904180418431403184a043108210619491844381a08140818041843184a021a0431040a1a081a041403143104031431043814031431084a14031))).map Grid.toRows)
private def box17503_9_gram512_run0 : Option (Grid 11) := box17503_9_gram512_run0Rows.map Grid.ofRows
private theorem box17503_9_gram512_run0_eq : (box17503_9_gram510_right.bind (run row17503Orientation.signs 8 0xa852a2918291a92192a082a021a0a940a92021a9a28591849084906292a18431403184a082a0a980213043103210a28591849084608443818671904180418431403184a043108210619491844381a08140818041843184a021a0431040a1a081a041403143104031431043814031431084a14031)) = box17503_9_gram512_run0 := by decide +kernel

private def box17503_9_gram512_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram512_run0.bind (run row17503Orientation.signs 8 0xa852a2918291a92192a082a021a0a940a92021a9a28591849084906292a18431403184a082a0a980213043103210a28591849084608443818671904180418431403184a043108210619491844381a08140818041843184a021a0431040a1a081a0414031))).map Grid.toRows)
private def box17503_9_gram512_run8 : Option (Grid 11) := box17503_9_gram512_run8Rows.map Grid.ofRows
private theorem box17503_9_gram512_run8_eq : (box17503_9_gram512_run0.bind (run row17503Orientation.signs 8 0xa852a2918291a92192a082a021a0a940a92021a9a28591849084906292a18431403184a082a0a980213043103210a28591849084608443818671904180418431403184a043108210619491844381a08140818041843184a021a0431040a1a081a0414031)) = box17503_9_gram512_run8 := by decide +kernel

private def box17503_9_gram512_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram512_run8.bind (run row17503Orientation.signs 8 0xa852a2918291a92192a082a021a0a940a92021a9a28591849084906292a18431403184a082a0a980213043103210a28591849084608443818671904180418431403184a043108210619491844381a08140818041))).map Grid.toRows)
private def box17503_9_gram512_run16 : Option (Grid 11) := box17503_9_gram512_run16Rows.map Grid.ofRows
private theorem box17503_9_gram512_run16_eq : (box17503_9_gram512_run8.bind (run row17503Orientation.signs 8 0xa852a2918291a92192a082a021a0a940a92021a9a28591849084906292a18431403184a082a0a980213043103210a28591849084608443818671904180418431403184a043108210619491844381a08140818041)) = box17503_9_gram512_run16 := by decide +kernel

private def box17503_9_gram512_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram512_run16.bind (run row17503Orientation.signs 8 0xa852a2918291a92192a082a021a0a940a92021a9a28591849084906292a18431403184a082a0a980213043103210a28591849084608443818671904180418431403184a0))).map Grid.toRows)
private def box17503_9_gram512_run24 : Option (Grid 11) := box17503_9_gram512_run24Rows.map Grid.ofRows
private theorem box17503_9_gram512_run24_eq : (box17503_9_gram512_run16.bind (run row17503Orientation.signs 8 0xa852a2918291a92192a082a021a0a940a92021a9a28591849084906292a18431403184a082a0a980213043103210a28591849084608443818671904180418431403184a0)) = box17503_9_gram512_run24 := by decide +kernel

private def box17503_9_gram512_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram512_run24.bind (run row17503Orientation.signs 8 0xa852a2918291a92192a082a021a0a940a92021a9a28591849084906292a18431403184a082a0a980213043103210a28591849084))).map Grid.toRows)
private def box17503_9_gram512_run32 : Option (Grid 11) := box17503_9_gram512_run32Rows.map Grid.ofRows
private theorem box17503_9_gram512_run32_eq : (box17503_9_gram512_run24.bind (run row17503Orientation.signs 8 0xa852a2918291a92192a082a021a0a940a92021a9a28591849084906292a18431403184a082a0a980213043103210a28591849084)) = box17503_9_gram512_run32 := by decide +kernel

private def box17503_9_gram512_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram512_run32.bind (run row17503Orientation.signs 8 0xa852a2918291a92192a082a021a0a940a92021a9a28591849084906292a18431403184a0))).map Grid.toRows)
private def box17503_9_gram512_run40 : Option (Grid 11) := box17503_9_gram512_run40Rows.map Grid.ofRows
private theorem box17503_9_gram512_run40_eq : (box17503_9_gram512_run32.bind (run row17503Orientation.signs 8 0xa852a2918291a92192a082a021a0a940a92021a9a28591849084906292a18431403184a0)) = box17503_9_gram512_run40 := by decide +kernel

private def box17503_9_gram512_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram512_run40.bind (run row17503Orientation.signs 8 0xa852a2918291a92192a082a021a0a940a92021a9))).map Grid.toRows)
private def box17503_9_gram512_run48 : Option (Grid 11) := box17503_9_gram512_run48Rows.map Grid.ofRows
private theorem box17503_9_gram512_run48_eq : (box17503_9_gram512_run40.bind (run row17503Orientation.signs 8 0xa852a2918291a92192a082a021a0a940a92021a9)) = box17503_9_gram512_run48 := by decide +kernel

private def box17503_9_gram512_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram512_run48.bind (run row17503Orientation.signs 2 0xa852a291))).map Grid.toRows)
private def box17503_9_gram512_run56 : Option (Grid 11) := box17503_9_gram512_run56Rows.map Grid.ofRows
private theorem box17503_9_gram512_run56_eq : (box17503_9_gram512_run48.bind (run row17503Orientation.signs 2 0xa852a291)) = box17503_9_gram512_run56 := by decide +kernel

private theorem box17503_9_gram512_run : box17503_9_gram510_right.bind (run row17503Orientation.signs 58 0xa852a2918291a92192a082a021a0a940a92021a9a28591849084906292a18431403184a082a0a980213043103210a28591849084608443818671904180418431403184a043108210619491844381a08140818041843184a021a0431040a1a081a041403143104031431043814031431084a14031) = box17503_9_gram512_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0xa852a2918291a92192a082a021a0a940a92021a9a28591849084906292a18431403184a082a0a980213043103210a28591849084608443818671904180418431403184a043108210619491844381a08140818041843184a021a0431040a1a081a041403143104031431043814031431084a14031 box17503_9_gram512_run0_eq (run_from_eq row17503Orientation.signs 8 42 0xa852a2918291a92192a082a021a0a940a92021a9a28591849084906292a18431403184a082a0a980213043103210a28591849084608443818671904180418431403184a043108210619491844381a08140818041843184a021a0431040a1a081a0414031 box17503_9_gram512_run8_eq (run_from_eq row17503Orientation.signs 8 34 0xa852a2918291a92192a082a021a0a940a92021a9a28591849084906292a18431403184a082a0a980213043103210a28591849084608443818671904180418431403184a043108210619491844381a08140818041 box17503_9_gram512_run16_eq (run_from_eq row17503Orientation.signs 8 26 0xa852a2918291a92192a082a021a0a940a92021a9a28591849084906292a18431403184a082a0a980213043103210a28591849084608443818671904180418431403184a0 box17503_9_gram512_run24_eq (run_from_eq row17503Orientation.signs 8 18 0xa852a2918291a92192a082a021a0a940a92021a9a28591849084906292a18431403184a082a0a980213043103210a28591849084 box17503_9_gram512_run32_eq (run_from_eq row17503Orientation.signs 8 10 0xa852a2918291a92192a082a021a0a940a92021a9a28591849084906292a18431403184a0 box17503_9_gram512_run40_eq (run_from_eq row17503Orientation.signs 8 2 0xa852a2918291a92192a082a021a0a940a92021a9 box17503_9_gram512_run48_eq (box17503_9_gram512_run56_eq)))))))

def box17503_9_gram512 : Tree 11 := .close 58 0xa852a2918291a92192a082a021a0a940a92021a9a28591849084906292a18431403184a082a0a980213043103210a28591849084608443818671904180418431403184a043108210619491844381a08140818041843184a021a0431040a1a081a041403143104031431043814031431084a14031
private theorem box17503_9_gram512_checked : box17503_9_gram512.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram510_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram512_run (by decide +kernel)

def box17503_9_gram510 : Tree 11 := .split 2 0x43818731 1 10 (123071375937892) box17503_9_gram511 box17503_9_gram512
private theorem box17503_9_gram510_checked : box17503_9_gram510.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram509_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram510_run box17503_9_gram510_left_eq box17503_9_gram510_right_eq box17503_9_gram511_checked box17503_9_gram512_checked

private theorem box17503_9_gram513_run : box17503_9_gram509_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram509_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram509_right

private def box17503_9_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram509_right 0 0 1 10 (123071375937892) false).map Grid.toRows)
private def box17503_9_gram513_left : Option (Grid 11) := box17503_9_gram513_leftRows.map Grid.ofRows
private theorem box17503_9_gram513_left_eq : splitChild? row17503Orientation.signs box17503_9_gram509_right 0 0 1 10 (123071375937892) false = box17503_9_gram513_left := by decide +kernel

private def box17503_9_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram509_right 0 0 1 10 (123071375937892) true).map Grid.toRows)
private def box17503_9_gram513_right : Option (Grid 11) := box17503_9_gram513_rightRows.map Grid.ofRows
private theorem box17503_9_gram513_right_eq : splitChild? row17503Orientation.signs box17503_9_gram509_right 0 0 1 10 (123071375937892) true = box17503_9_gram513_right := by decide +kernel

private def box17503_9_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram513_left.bind (run row17503Orientation.signs 4 0xa041408184a1a371))).map Grid.toRows)
private def box17503_9_gram514_run0 : Option (Grid 11) := box17503_9_gram514_run0Rows.map Grid.ofRows
private theorem box17503_9_gram514_run0_eq : (box17503_9_gram513_left.bind (run row17503Orientation.signs 4 0xa041408184a1a371)) = box17503_9_gram514_run0 := by decide +kernel

private theorem box17503_9_gram514_run : box17503_9_gram513_left.bind (run row17503Orientation.signs 4 0xa041408184a1a371) = box17503_9_gram514_run0 :=
  box17503_9_gram514_run0_eq

private def box17503_9_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram514_run0 0 0 8 10 (-123071375937893) false).map Grid.toRows)
private def box17503_9_gram514_left : Option (Grid 11) := box17503_9_gram514_leftRows.map Grid.ofRows
private theorem box17503_9_gram514_left_eq : splitChild? row17503Orientation.signs box17503_9_gram514_run0 0 0 8 10 (-123071375937893) false = box17503_9_gram514_left := by decide +kernel

private def box17503_9_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram514_run0 0 0 8 10 (-123071375937893) true).map Grid.toRows)
private def box17503_9_gram514_right : Option (Grid 11) := box17503_9_gram514_rightRows.map Grid.ofRows
private theorem box17503_9_gram514_right_eq : splitChild? row17503Orientation.signs box17503_9_gram514_run0 0 0 8 10 (-123071375937893) true = box17503_9_gram514_right := by decide +kernel

private def box17503_9_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram514_left.bind (run row17503Orientation.signs 8 0x408184a0a081a0415183408153a882a5a28584a1))).map Grid.toRows)
private def box17503_9_gram515_run0 : Option (Grid 11) := box17503_9_gram515_run0Rows.map Grid.ofRows
private theorem box17503_9_gram515_run0_eq : (box17503_9_gram514_left.bind (run row17503Orientation.signs 8 0x408184a0a081a0415183408153a882a5a28584a1)) = box17503_9_gram515_run0 := by decide +kernel

private def box17503_9_gram515_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram515_run0.bind (run row17503Orientation.signs 2 0x408184a0))).map Grid.toRows)
private def box17503_9_gram515_run8 : Option (Grid 11) := box17503_9_gram515_run8Rows.map Grid.ofRows
private theorem box17503_9_gram515_run8_eq : (box17503_9_gram515_run0.bind (run row17503Orientation.signs 2 0x408184a0)) = box17503_9_gram515_run8 := by decide +kernel

private theorem box17503_9_gram515_run : box17503_9_gram514_left.bind (run row17503Orientation.signs 10 0x408184a0a081a0415183408153a882a5a28584a1) = box17503_9_gram515_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x408184a0a081a0415183408153a882a5a28584a1 box17503_9_gram515_run0_eq (box17503_9_gram515_run8_eq)

private def box17503_9_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram515_run8 0 0 1 8 (76568496231627) false).map Grid.toRows)
private def box17503_9_gram515_left : Option (Grid 11) := box17503_9_gram515_leftRows.map Grid.ofRows
private theorem box17503_9_gram515_left_eq : splitChild? row17503Orientation.signs box17503_9_gram515_run8 0 0 1 8 (76568496231627) false = box17503_9_gram515_left := by decide +kernel

private def box17503_9_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram515_run8 0 0 1 8 (76568496231627) true).map Grid.toRows)
private def box17503_9_gram515_right : Option (Grid 11) := box17503_9_gram515_rightRows.map Grid.ofRows
private theorem box17503_9_gram515_right_eq : splitChild? row17503Orientation.signs box17503_9_gram515_run8 0 0 1 8 (76568496231627) true = box17503_9_gram515_right := by decide +kernel

private def box17503_9_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram515_left.bind (run row17503Orientation.signs 8 0x9082906260328291928190819041923182a021808210321021a8a2859384918482a184a021804310a0814081803184a0))).map Grid.toRows)
private def box17503_9_gram516_run0 : Option (Grid 11) := box17503_9_gram516_run0Rows.map Grid.ofRows
private theorem box17503_9_gram516_run0_eq : (box17503_9_gram515_left.bind (run row17503Orientation.signs 8 0x9082906260328291928190819041923182a021808210321021a8a2859384918482a184a021804310a0814081803184a0)) = box17503_9_gram516_run0 := by decide +kernel

private def box17503_9_gram516_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram516_run0.bind (run row17503Orientation.signs 8 0x9082906260328291928190819041923182a021808210321021a8a28593849184))).map Grid.toRows)
private def box17503_9_gram516_run8 : Option (Grid 11) := box17503_9_gram516_run8Rows.map Grid.ofRows
private theorem box17503_9_gram516_run8_eq : (box17503_9_gram516_run0.bind (run row17503Orientation.signs 8 0x9082906260328291928190819041923182a021808210321021a8a28593849184)) = box17503_9_gram516_run8 := by decide +kernel

private def box17503_9_gram516_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram516_run8.bind (run row17503Orientation.signs 8 0x90829062603282919281908190419231))).map Grid.toRows)
private def box17503_9_gram516_run16 : Option (Grid 11) := box17503_9_gram516_run16Rows.map Grid.ofRows
private theorem box17503_9_gram516_run16_eq : (box17503_9_gram516_run8.bind (run row17503Orientation.signs 8 0x90829062603282919281908190419231)) = box17503_9_gram516_run16 := by decide +kernel

private theorem box17503_9_gram516_run : box17503_9_gram515_left.bind (run row17503Orientation.signs 24 0x9082906260328291928190819041923182a021808210321021a8a2859384918482a184a021804310a0814081803184a0) = box17503_9_gram516_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x9082906260328291928190819041923182a021808210321021a8a2859384918482a184a021804310a0814081803184a0 box17503_9_gram516_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x9082906260328291928190819041923182a021808210321021a8a28593849184 box17503_9_gram516_run8_eq (box17503_9_gram516_run16_eq))

def box17503_9_gram516 : Tree 11 := .close 24 0x9082906260328291928190819041923182a021808210321021a8a2859384918482a184a021804310a0814081803184a0
private theorem box17503_9_gram516_checked : box17503_9_gram516.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram515_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram516_run (by decide +kernel)

private def box17503_9_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram515_right.bind (run row17503Orientation.signs 8 0x219821a772969276a285976272a1928182a02180a285918492a182a1a28182a0a9802180a2858254428184a042a04210918454a1408184a0218051a8a08140818031))).map Grid.toRows)
private def box17503_9_gram517_run0 : Option (Grid 11) := box17503_9_gram517_run0Rows.map Grid.ofRows
private theorem box17503_9_gram517_run0_eq : (box17503_9_gram515_right.bind (run row17503Orientation.signs 8 0x219821a772969276a285976272a1928182a02180a285918492a182a1a28182a0a9802180a2858254428184a042a04210918454a1408184a0218051a8a08140818031)) = box17503_9_gram517_run0 := by decide +kernel

private def box17503_9_gram517_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram517_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a285976272a1928182a02180a285918492a182a1a28182a0a9802180a2858254428184a042a042109184))).map Grid.toRows)
private def box17503_9_gram517_run8 : Option (Grid 11) := box17503_9_gram517_run8Rows.map Grid.ofRows
private theorem box17503_9_gram517_run8_eq : (box17503_9_gram517_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a285976272a1928182a02180a285918492a182a1a28182a0a9802180a2858254428184a042a042109184)) = box17503_9_gram517_run8 := by decide +kernel

private def box17503_9_gram517_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram517_run8.bind (run row17503Orientation.signs 8 0x219821a772969276a285976272a1928182a02180a285918492a182a1a28182a0a980))).map Grid.toRows)
private def box17503_9_gram517_run16 : Option (Grid 11) := box17503_9_gram517_run16Rows.map Grid.ofRows
private theorem box17503_9_gram517_run16_eq : (box17503_9_gram517_run8.bind (run row17503Orientation.signs 8 0x219821a772969276a285976272a1928182a02180a285918492a182a1a28182a0a980)) = box17503_9_gram517_run16 := by decide +kernel

private def box17503_9_gram517_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram517_run16.bind (run row17503Orientation.signs 8 0x219821a772969276a285976272a1928182a0))).map Grid.toRows)
private def box17503_9_gram517_run24 : Option (Grid 11) := box17503_9_gram517_run24Rows.map Grid.ofRows
private theorem box17503_9_gram517_run24_eq : (box17503_9_gram517_run16.bind (run row17503Orientation.signs 8 0x219821a772969276a285976272a1928182a0)) = box17503_9_gram517_run24 := by decide +kernel

private def box17503_9_gram517_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram517_run24.bind (run row17503Orientation.signs 1 0x2198))).map Grid.toRows)
private def box17503_9_gram517_run32 : Option (Grid 11) := box17503_9_gram517_run32Rows.map Grid.ofRows
private theorem box17503_9_gram517_run32_eq : (box17503_9_gram517_run24.bind (run row17503Orientation.signs 1 0x2198)) = box17503_9_gram517_run32 := by decide +kernel

private theorem box17503_9_gram517_run : box17503_9_gram515_right.bind (run row17503Orientation.signs 33 0x219821a772969276a285976272a1928182a02180a285918492a182a1a28182a0a9802180a2858254428184a042a04210918454a1408184a0218051a8a08140818031) = box17503_9_gram517_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x219821a772969276a285976272a1928182a02180a285918492a182a1a28182a0a9802180a2858254428184a042a04210918454a1408184a0218051a8a08140818031 box17503_9_gram517_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x219821a772969276a285976272a1928182a02180a285918492a182a1a28182a0a9802180a2858254428184a042a042109184 box17503_9_gram517_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x219821a772969276a285976272a1928182a02180a285918492a182a1a28182a0a980 box17503_9_gram517_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x219821a772969276a285976272a1928182a0 box17503_9_gram517_run24_eq (box17503_9_gram517_run32_eq))))

def box17503_9_gram517 : Tree 11 := .close 33 0x219821a772969276a285976272a1928182a02180a285918492a182a1a28182a0a9802180a2858254428184a042a04210918454a1408184a0218051a8a08140818031
private theorem box17503_9_gram517_checked : box17503_9_gram517.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram515_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram517_run (by decide +kernel)

def box17503_9_gram515 : Tree 11 := .split 10 0x408184a0a081a0415183408153a882a5a28584a1 1 8 (76568496231627) box17503_9_gram516 box17503_9_gram517
private theorem box17503_9_gram515_checked : box17503_9_gram515.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram514_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram515_run box17503_9_gram515_left_eq box17503_9_gram515_right_eq box17503_9_gram516_checked box17503_9_gram517_checked

private def box17503_9_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram514_right.bind (run row17503Orientation.signs 6 0x9041918484a0408184a0a081))).map Grid.toRows)
private def box17503_9_gram518_run0 : Option (Grid 11) := box17503_9_gram518_run0Rows.map Grid.ofRows
private theorem box17503_9_gram518_run0_eq : (box17503_9_gram514_right.bind (run row17503Orientation.signs 6 0x9041918484a0408184a0a081)) = box17503_9_gram518_run0 := by decide +kernel

private theorem box17503_9_gram518_run : box17503_9_gram514_right.bind (run row17503Orientation.signs 6 0x9041918484a0408184a0a081) = box17503_9_gram518_run0 :=
  box17503_9_gram518_run0_eq

private def box17503_9_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram518_run0 0 0 1 8 (76568496231627) false).map Grid.toRows)
private def box17503_9_gram518_left : Option (Grid 11) := box17503_9_gram518_leftRows.map Grid.ofRows
private theorem box17503_9_gram518_left_eq : splitChild? row17503Orientation.signs box17503_9_gram518_run0 0 0 1 8 (76568496231627) false = box17503_9_gram518_left := by decide +kernel

private def box17503_9_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram518_run0 0 0 1 8 (76568496231627) true).map Grid.toRows)
private def box17503_9_gram518_right : Option (Grid 11) := box17503_9_gram518_rightRows.map Grid.ofRows
private theorem box17503_9_gram518_right_eq : splitChild? row17503Orientation.signs box17503_9_gram518_run0 0 0 1 8 (76568496231627) true = box17503_9_gram518_right := by decide +kernel

private def box17503_9_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram518_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731))).map Grid.toRows)
private def box17503_9_gram519_run0 : Option (Grid 11) := box17503_9_gram519_run0Rows.map Grid.ofRows
private theorem box17503_9_gram519_run0_eq : (box17503_9_gram518_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731)) = box17503_9_gram519_run0 := by decide +kernel

private theorem box17503_9_gram519_run : box17503_9_gram518_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731) = box17503_9_gram519_run0 :=
  box17503_9_gram519_run0_eq

def box17503_9_gram519 : Tree 11 := .close 4 0xa87387a1a3818731
private theorem box17503_9_gram519_checked : box17503_9_gram519.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram518_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram519_run (by decide +kernel)

private def box17503_9_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram518_right.bind (run row17503Orientation.signs 6 0x9084408184a0a08140818031))).map Grid.toRows)
private def box17503_9_gram520_run0 : Option (Grid 11) := box17503_9_gram520_run0Rows.map Grid.ofRows
private theorem box17503_9_gram520_run0_eq : (box17503_9_gram518_right.bind (run row17503Orientation.signs 6 0x9084408184a0a08140818031)) = box17503_9_gram520_run0 := by decide +kernel

private theorem box17503_9_gram520_run : box17503_9_gram518_right.bind (run row17503Orientation.signs 6 0x9084408184a0a08140818031) = box17503_9_gram520_run0 :=
  box17503_9_gram520_run0_eq

private def box17503_9_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram520_run0 0 0 1 10 (110497207829156) false).map Grid.toRows)
private def box17503_9_gram520_left : Option (Grid 11) := box17503_9_gram520_leftRows.map Grid.ofRows
private theorem box17503_9_gram520_left_eq : splitChild? row17503Orientation.signs box17503_9_gram520_run0 0 0 1 10 (110497207829156) false = box17503_9_gram520_left := by decide +kernel

private def box17503_9_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram520_run0 0 0 1 10 (110497207829156) true).map Grid.toRows)
private def box17503_9_gram520_right : Option (Grid 11) := box17503_9_gram520_rightRows.map Grid.ofRows
private theorem box17503_9_gram520_right_eq : splitChild? row17503Orientation.signs box17503_9_gram520_run0 0 0 1 10 (110497207829156) true = box17503_9_gram520_right := by decide +kernel

private def box17503_9_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram520_left.bind (run row17503Orientation.signs 8 0x905292a150a1a9819081a871a071a251803121a09580a25050a85187a087918471837083817350a287a175a175a851a887a3a381a081))).map Grid.toRows)
private def box17503_9_gram521_run0 : Option (Grid 11) := box17503_9_gram521_run0Rows.map Grid.ofRows
private theorem box17503_9_gram521_run0_eq : (box17503_9_gram520_left.bind (run row17503Orientation.signs 8 0x905292a150a1a9819081a871a071a251803121a09580a25050a85187a087918471837083817350a287a175a175a851a887a3a381a081)) = box17503_9_gram521_run0 := by decide +kernel

private def box17503_9_gram521_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram521_run0.bind (run row17503Orientation.signs 8 0x905292a150a1a9819081a871a071a251803121a09580a25050a85187a0879184718370838173))).map Grid.toRows)
private def box17503_9_gram521_run8 : Option (Grid 11) := box17503_9_gram521_run8Rows.map Grid.ofRows
private theorem box17503_9_gram521_run8_eq : (box17503_9_gram521_run0.bind (run row17503Orientation.signs 8 0x905292a150a1a9819081a871a071a251803121a09580a25050a85187a0879184718370838173)) = box17503_9_gram521_run8 := by decide +kernel

private def box17503_9_gram521_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram521_run8.bind (run row17503Orientation.signs 8 0x905292a150a1a9819081a871a071a251803121a09580))).map Grid.toRows)
private def box17503_9_gram521_run16 : Option (Grid 11) := box17503_9_gram521_run16Rows.map Grid.ofRows
private theorem box17503_9_gram521_run16_eq : (box17503_9_gram521_run8.bind (run row17503Orientation.signs 8 0x905292a150a1a9819081a871a071a251803121a09580)) = box17503_9_gram521_run16 := by decide +kernel

private def box17503_9_gram521_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram521_run16.bind (run row17503Orientation.signs 3 0x905292a150a1))).map Grid.toRows)
private def box17503_9_gram521_run24 : Option (Grid 11) := box17503_9_gram521_run24Rows.map Grid.ofRows
private theorem box17503_9_gram521_run24_eq : (box17503_9_gram521_run16.bind (run row17503Orientation.signs 3 0x905292a150a1)) = box17503_9_gram521_run24 := by decide +kernel

private theorem box17503_9_gram521_run : box17503_9_gram520_left.bind (run row17503Orientation.signs 27 0x905292a150a1a9819081a871a071a251803121a09580a25050a85187a087918471837083817350a287a175a175a851a887a3a381a081) = box17503_9_gram521_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x905292a150a1a9819081a871a071a251803121a09580a25050a85187a087918471837083817350a287a175a175a851a887a3a381a081 box17503_9_gram521_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x905292a150a1a9819081a871a071a251803121a09580a25050a85187a0879184718370838173 box17503_9_gram521_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a150a1a9819081a871a071a251803121a09580 box17503_9_gram521_run16_eq (box17503_9_gram521_run24_eq)))

def box17503_9_gram521 : Tree 11 := .close 27 0x905292a150a1a9819081a871a071a251803121a09580a25050a85187a087918471837083817350a287a175a175a851a887a3a381a081
private theorem box17503_9_gram521_checked : box17503_9_gram521.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram520_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram521_run (by decide +kernel)

private def box17503_9_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram520_right.bind (run row17503Orientation.signs 8 0x93212130321021a99276a2859184a98197819381827184a072302130321070a8a0879184718387a1408184a021a087a3a381a041))).map Grid.toRows)
private def box17503_9_gram522_run0 : Option (Grid 11) := box17503_9_gram522_run0Rows.map Grid.ofRows
private theorem box17503_9_gram522_run0_eq : (box17503_9_gram520_right.bind (run row17503Orientation.signs 8 0x93212130321021a99276a2859184a98197819381827184a072302130321070a8a0879184718387a1408184a021a087a3a381a041)) = box17503_9_gram522_run0 := by decide +kernel

private def box17503_9_gram522_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram522_run0.bind (run row17503Orientation.signs 8 0x93212130321021a99276a2859184a98197819381827184a072302130321070a8a0879184))).map Grid.toRows)
private def box17503_9_gram522_run8 : Option (Grid 11) := box17503_9_gram522_run8Rows.map Grid.ofRows
private theorem box17503_9_gram522_run8_eq : (box17503_9_gram522_run0.bind (run row17503Orientation.signs 8 0x93212130321021a99276a2859184a98197819381827184a072302130321070a8a0879184)) = box17503_9_gram522_run8 := by decide +kernel

private def box17503_9_gram522_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram522_run8.bind (run row17503Orientation.signs 8 0x93212130321021a99276a2859184a98197819381))).map Grid.toRows)
private def box17503_9_gram522_run16 : Option (Grid 11) := box17503_9_gram522_run16Rows.map Grid.ofRows
private theorem box17503_9_gram522_run16_eq : (box17503_9_gram522_run8.bind (run row17503Orientation.signs 8 0x93212130321021a99276a2859184a98197819381)) = box17503_9_gram522_run16 := by decide +kernel

private def box17503_9_gram522_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram522_run16.bind (run row17503Orientation.signs 2 0x93212130))).map Grid.toRows)
private def box17503_9_gram522_run24 : Option (Grid 11) := box17503_9_gram522_run24Rows.map Grid.ofRows
private theorem box17503_9_gram522_run24_eq : (box17503_9_gram522_run16.bind (run row17503Orientation.signs 2 0x93212130)) = box17503_9_gram522_run24 := by decide +kernel

private theorem box17503_9_gram522_run : box17503_9_gram520_right.bind (run row17503Orientation.signs 26 0x93212130321021a99276a2859184a98197819381827184a072302130321070a8a0879184718387a1408184a021a087a3a381a041) = box17503_9_gram522_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x93212130321021a99276a2859184a98197819381827184a072302130321070a8a0879184718387a1408184a021a087a3a381a041 box17503_9_gram522_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x93212130321021a99276a2859184a98197819381827184a072302130321070a8a0879184 box17503_9_gram522_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x93212130321021a99276a2859184a98197819381 box17503_9_gram522_run16_eq (box17503_9_gram522_run24_eq)))

def box17503_9_gram522 : Tree 11 := .close 26 0x93212130321021a99276a2859184a98197819381827184a072302130321070a8a0879184718387a1408184a021a087a3a381a041
private theorem box17503_9_gram522_checked : box17503_9_gram522.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram520_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram522_run (by decide +kernel)

def box17503_9_gram520 : Tree 11 := .split 6 0x9084408184a0a08140818031 1 10 (110497207829156) box17503_9_gram521 box17503_9_gram522
private theorem box17503_9_gram520_checked : box17503_9_gram520.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram518_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram520_run box17503_9_gram520_left_eq box17503_9_gram520_right_eq box17503_9_gram521_checked box17503_9_gram522_checked

def box17503_9_gram518 : Tree 11 := .split 6 0x9041918484a0408184a0a081 1 8 (76568496231627) box17503_9_gram519 box17503_9_gram520
private theorem box17503_9_gram518_checked : box17503_9_gram518.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram514_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram518_run box17503_9_gram518_left_eq box17503_9_gram518_right_eq box17503_9_gram519_checked box17503_9_gram520_checked

def box17503_9_gram514 : Tree 11 := .split 4 0xa041408184a1a371 8 10 (-123071375937893) box17503_9_gram515 box17503_9_gram518
private theorem box17503_9_gram514_checked : box17503_9_gram514.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram513_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram514_run box17503_9_gram514_left_eq box17503_9_gram514_right_eq box17503_9_gram515_checked box17503_9_gram518_checked

private def box17503_9_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram513_right.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_9_gram523_run0 : Option (Grid 11) := box17503_9_gram523_run0Rows.map Grid.ofRows
private theorem box17503_9_gram523_run0_eq : (box17503_9_gram513_right.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_9_gram523_run0 := by decide +kernel

private theorem box17503_9_gram523_run : box17503_9_gram513_right.bind (run row17503Orientation.signs 1 0x91a4) = box17503_9_gram523_run0 :=
  box17503_9_gram523_run0_eq

private def box17503_9_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram523_run0 0 0 8 10 (-123071375937893) false).map Grid.toRows)
private def box17503_9_gram523_left : Option (Grid 11) := box17503_9_gram523_leftRows.map Grid.ofRows
private theorem box17503_9_gram523_left_eq : splitChild? row17503Orientation.signs box17503_9_gram523_run0 0 0 8 10 (-123071375937893) false = box17503_9_gram523_left := by decide +kernel

private def box17503_9_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram523_run0 0 0 8 10 (-123071375937893) true).map Grid.toRows)
private def box17503_9_gram523_right : Option (Grid 11) := box17503_9_gram523_rightRows.map Grid.ofRows
private theorem box17503_9_gram523_right_eq : splitChild? row17503Orientation.signs box17503_9_gram523_run0 0 0 8 10 (-123071375937893) true = box17503_9_gram523_right := by decide +kernel

private def box17503_9_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram523_left.bind (run row17503Orientation.signs 4 0xa041408182a584a1))).map Grid.toRows)
private def box17503_9_gram524_run0 : Option (Grid 11) := box17503_9_gram524_run0Rows.map Grid.ofRows
private theorem box17503_9_gram524_run0_eq : (box17503_9_gram523_left.bind (run row17503Orientation.signs 4 0xa041408182a584a1)) = box17503_9_gram524_run0 := by decide +kernel

private theorem box17503_9_gram524_run : box17503_9_gram523_left.bind (run row17503Orientation.signs 4 0xa041408182a584a1) = box17503_9_gram524_run0 :=
  box17503_9_gram524_run0_eq

private def box17503_9_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram524_run0 0 0 1 8 (76568496231627) false).map Grid.toRows)
private def box17503_9_gram524_left : Option (Grid 11) := box17503_9_gram524_leftRows.map Grid.ofRows
private theorem box17503_9_gram524_left_eq : splitChild? row17503Orientation.signs box17503_9_gram524_run0 0 0 1 8 (76568496231627) false = box17503_9_gram524_left := by decide +kernel

private def box17503_9_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram524_run0 0 0 1 8 (76568496231627) true).map Grid.toRows)
private def box17503_9_gram524_right : Option (Grid 11) := box17503_9_gram524_rightRows.map Grid.ofRows
private theorem box17503_9_gram524_right_eq : splitChild? row17503Orientation.signs box17503_9_gram524_run0 0 0 1 8 (76568496231627) true = box17503_9_gram524_right := by decide +kernel

private def box17503_9_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram524_left.bind (run row17503Orientation.signs 8 0x4210219840989052928182a0958042802180a2859184908482544081924184a04280421091844081904184a0218050a8a0818031))).map Grid.toRows)
private def box17503_9_gram525_run0 : Option (Grid 11) := box17503_9_gram525_run0Rows.map Grid.ofRows
private theorem box17503_9_gram525_run0_eq : (box17503_9_gram524_left.bind (run row17503Orientation.signs 8 0x4210219840989052928182a0958042802180a2859184908482544081924184a04280421091844081904184a0218050a8a0818031)) = box17503_9_gram525_run0 := by decide +kernel

private def box17503_9_gram525_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram525_run0.bind (run row17503Orientation.signs 8 0x4210219840989052928182a0958042802180a2859184908482544081924184a042804210))).map Grid.toRows)
private def box17503_9_gram525_run8 : Option (Grid 11) := box17503_9_gram525_run8Rows.map Grid.ofRows
private theorem box17503_9_gram525_run8_eq : (box17503_9_gram525_run0.bind (run row17503Orientation.signs 8 0x4210219840989052928182a0958042802180a2859184908482544081924184a042804210)) = box17503_9_gram525_run8 := by decide +kernel

private def box17503_9_gram525_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram525_run8.bind (run row17503Orientation.signs 8 0x4210219840989052928182a0958042802180a285))).map Grid.toRows)
private def box17503_9_gram525_run16 : Option (Grid 11) := box17503_9_gram525_run16Rows.map Grid.ofRows
private theorem box17503_9_gram525_run16_eq : (box17503_9_gram525_run8.bind (run row17503Orientation.signs 8 0x4210219840989052928182a0958042802180a285)) = box17503_9_gram525_run16 := by decide +kernel

private def box17503_9_gram525_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram525_run16.bind (run row17503Orientation.signs 2 0x42102198))).map Grid.toRows)
private def box17503_9_gram525_run24 : Option (Grid 11) := box17503_9_gram525_run24Rows.map Grid.ofRows
private theorem box17503_9_gram525_run24_eq : (box17503_9_gram525_run16.bind (run row17503Orientation.signs 2 0x42102198)) = box17503_9_gram525_run24 := by decide +kernel

private theorem box17503_9_gram525_run : box17503_9_gram524_left.bind (run row17503Orientation.signs 26 0x4210219840989052928182a0958042802180a2859184908482544081924184a04280421091844081904184a0218050a8a0818031) = box17503_9_gram525_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x4210219840989052928182a0958042802180a2859184908482544081924184a04280421091844081904184a0218050a8a0818031 box17503_9_gram525_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x4210219840989052928182a0958042802180a2859184908482544081924184a042804210 box17503_9_gram525_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x4210219840989052928182a0958042802180a285 box17503_9_gram525_run16_eq (box17503_9_gram525_run24_eq)))

def box17503_9_gram525 : Tree 11 := .close 26 0x4210219840989052928182a0958042802180a2859184908482544081924184a04280421091844081904184a0218050a8a0818031
private theorem box17503_9_gram525_checked : box17503_9_gram525.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram524_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram525_run (by decide +kernel)

private def box17503_9_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram524_right.bind (run row17503Orientation.signs 8 0x84104098809490a292a19081a941a28591a2a08282a0a9802180a285904184a082a0a285825442804281408184a04210a0814081a041218084a140818031))).map Grid.toRows)
private def box17503_9_gram526_run0 : Option (Grid 11) := box17503_9_gram526_run0Rows.map Grid.ofRows
private theorem box17503_9_gram526_run0_eq : (box17503_9_gram524_right.bind (run row17503Orientation.signs 8 0x84104098809490a292a19081a941a28591a2a08282a0a9802180a285904184a082a0a285825442804281408184a04210a0814081a041218084a140818031)) = box17503_9_gram526_run0 := by decide +kernel

private def box17503_9_gram526_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram526_run0.bind (run row17503Orientation.signs 8 0x84104098809490a292a19081a941a28591a2a08282a0a9802180a285904184a082a0a285825442804281408184a0))).map Grid.toRows)
private def box17503_9_gram526_run8 : Option (Grid 11) := box17503_9_gram526_run8Rows.map Grid.ofRows
private theorem box17503_9_gram526_run8_eq : (box17503_9_gram526_run0.bind (run row17503Orientation.signs 8 0x84104098809490a292a19081a941a28591a2a08282a0a9802180a285904184a082a0a285825442804281408184a0)) = box17503_9_gram526_run8 := by decide +kernel

private def box17503_9_gram526_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram526_run8.bind (run row17503Orientation.signs 8 0x84104098809490a292a19081a941a28591a2a08282a0a9802180a2859041))).map Grid.toRows)
private def box17503_9_gram526_run16 : Option (Grid 11) := box17503_9_gram526_run16Rows.map Grid.ofRows
private theorem box17503_9_gram526_run16_eq : (box17503_9_gram526_run8.bind (run row17503Orientation.signs 8 0x84104098809490a292a19081a941a28591a2a08282a0a9802180a2859041)) = box17503_9_gram526_run16 := by decide +kernel

private def box17503_9_gram526_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram526_run16.bind (run row17503Orientation.signs 7 0x84104098809490a292a19081a941))).map Grid.toRows)
private def box17503_9_gram526_run24 : Option (Grid 11) := box17503_9_gram526_run24Rows.map Grid.ofRows
private theorem box17503_9_gram526_run24_eq : (box17503_9_gram526_run16.bind (run row17503Orientation.signs 7 0x84104098809490a292a19081a941)) = box17503_9_gram526_run24 := by decide +kernel

private theorem box17503_9_gram526_run : box17503_9_gram524_right.bind (run row17503Orientation.signs 31 0x84104098809490a292a19081a941a28591a2a08282a0a9802180a285904184a082a0a285825442804281408184a04210a0814081a041218084a140818031) = box17503_9_gram526_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x84104098809490a292a19081a941a28591a2a08282a0a9802180a285904184a082a0a285825442804281408184a04210a0814081a041218084a140818031 box17503_9_gram526_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x84104098809490a292a19081a941a28591a2a08282a0a9802180a285904184a082a0a285825442804281408184a0 box17503_9_gram526_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x84104098809490a292a19081a941a28591a2a08282a0a9802180a2859041 box17503_9_gram526_run16_eq (box17503_9_gram526_run24_eq)))

def box17503_9_gram526 : Tree 11 := .close 31 0x84104098809490a292a19081a941a28591a2a08282a0a9802180a285904184a082a0a285825442804281408184a04210a0814081a041218084a140818031
private theorem box17503_9_gram526_checked : box17503_9_gram526.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram524_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram526_run (by decide +kernel)

def box17503_9_gram524 : Tree 11 := .split 4 0xa041408182a584a1 1 8 (76568496231627) box17503_9_gram525 box17503_9_gram526
private theorem box17503_9_gram524_checked : box17503_9_gram524.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram523_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram524_run box17503_9_gram524_left_eq box17503_9_gram524_right_eq box17503_9_gram525_checked box17503_9_gram526_checked

private def box17503_9_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram523_right.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_9_gram527_run0 : Option (Grid 11) := box17503_9_gram527_run0Rows.map Grid.ofRows
private theorem box17503_9_gram527_run0_eq : (box17503_9_gram523_right.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_9_gram527_run0 := by decide +kernel

private theorem box17503_9_gram527_run : box17503_9_gram523_right.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_9_gram527_run0 :=
  box17503_9_gram527_run0_eq

private def box17503_9_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram527_run0 0 0 1 8 (76568496231627) false).map Grid.toRows)
private def box17503_9_gram527_left : Option (Grid 11) := box17503_9_gram527_leftRows.map Grid.ofRows
private theorem box17503_9_gram527_left_eq : splitChild? row17503Orientation.signs box17503_9_gram527_run0 0 0 1 8 (76568496231627) false = box17503_9_gram527_left := by decide +kernel

private def box17503_9_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram527_run0 0 0 1 8 (76568496231627) true).map Grid.toRows)
private def box17503_9_gram527_right : Option (Grid 11) := box17503_9_gram527_rightRows.map Grid.ofRows
private theorem box17503_9_gram527_right_eq : splitChild? row17503Orientation.signs box17503_9_gram527_run0 0 0 1 8 (76568496231627) true = box17503_9_gram527_right := by decide +kernel

private def box17503_9_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram527_left.bind (run row17503Orientation.signs 8 0x9052908192a0a28591849084923184a082a09580a250a94032109076908450a297819381a250918450a260524081904184a021a0a980a25070a850a850a2a081408187318031))).map Grid.toRows)
private def box17503_9_gram528_run0 : Option (Grid 11) := box17503_9_gram528_run0Rows.map Grid.ofRows
private theorem box17503_9_gram528_run0_eq : (box17503_9_gram527_left.bind (run row17503Orientation.signs 8 0x9052908192a0a28591849084923184a082a09580a250a94032109076908450a297819381a250918450a260524081904184a021a0a980a25070a850a850a2a081408187318031)) = box17503_9_gram528_run0 := by decide +kernel

private def box17503_9_gram528_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram528_run0.bind (run row17503Orientation.signs 8 0x9052908192a0a28591849084923184a082a09580a250a94032109076908450a297819381a250918450a260524081904184a021a0a980))).map Grid.toRows)
private def box17503_9_gram528_run8 : Option (Grid 11) := box17503_9_gram528_run8Rows.map Grid.ofRows
private theorem box17503_9_gram528_run8_eq : (box17503_9_gram528_run0.bind (run row17503Orientation.signs 8 0x9052908192a0a28591849084923184a082a09580a250a94032109076908450a297819381a250918450a260524081904184a021a0a980)) = box17503_9_gram528_run8 := by decide +kernel

private def box17503_9_gram528_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram528_run8.bind (run row17503Orientation.signs 8 0x9052908192a0a28591849084923184a082a09580a250a94032109076908450a297819381a250))).map Grid.toRows)
private def box17503_9_gram528_run16 : Option (Grid 11) := box17503_9_gram528_run16Rows.map Grid.ofRows
private theorem box17503_9_gram528_run16_eq : (box17503_9_gram528_run8.bind (run row17503Orientation.signs 8 0x9052908192a0a28591849084923184a082a09580a250a94032109076908450a297819381a250)) = box17503_9_gram528_run16 := by decide +kernel

private def box17503_9_gram528_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram528_run16.bind (run row17503Orientation.signs 8 0x9052908192a0a28591849084923184a082a09580a250))).map Grid.toRows)
private def box17503_9_gram528_run24 : Option (Grid 11) := box17503_9_gram528_run24Rows.map Grid.ofRows
private theorem box17503_9_gram528_run24_eq : (box17503_9_gram528_run16.bind (run row17503Orientation.signs 8 0x9052908192a0a28591849084923184a082a09580a250)) = box17503_9_gram528_run24 := by decide +kernel

private def box17503_9_gram528_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram528_run24.bind (run row17503Orientation.signs 3 0x9052908192a0))).map Grid.toRows)
private def box17503_9_gram528_run32 : Option (Grid 11) := box17503_9_gram528_run32Rows.map Grid.ofRows
private theorem box17503_9_gram528_run32_eq : (box17503_9_gram528_run24.bind (run row17503Orientation.signs 3 0x9052908192a0)) = box17503_9_gram528_run32 := by decide +kernel

private theorem box17503_9_gram528_run : box17503_9_gram527_left.bind (run row17503Orientation.signs 35 0x9052908192a0a28591849084923184a082a09580a250a94032109076908450a297819381a250918450a260524081904184a021a0a980a25070a850a850a2a081408187318031) = box17503_9_gram528_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x9052908192a0a28591849084923184a082a09580a250a94032109076908450a297819381a250918450a260524081904184a021a0a980a25070a850a850a2a081408187318031 box17503_9_gram528_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x9052908192a0a28591849084923184a082a09580a250a94032109076908450a297819381a250918450a260524081904184a021a0a980 box17503_9_gram528_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x9052908192a0a28591849084923184a082a09580a250a94032109076908450a297819381a250 box17503_9_gram528_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x9052908192a0a28591849084923184a082a09580a250 box17503_9_gram528_run24_eq (box17503_9_gram528_run32_eq))))

def box17503_9_gram528 : Tree 11 := .close 35 0x9052908192a0a28591849084923184a082a09580a250a94032109076908450a297819381a250918450a260524081904184a021a0a980a25070a850a850a2a081408187318031
private theorem box17503_9_gram528_checked : box17503_9_gram528.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram527_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram528_run (by decide +kernel)

private def box17503_9_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram527_right.bind (run row17503Orientation.signs 3 0x9041a0818031))).map Grid.toRows)
private def box17503_9_gram529_run0 : Option (Grid 11) := box17503_9_gram529_run0Rows.map Grid.ofRows
private theorem box17503_9_gram529_run0_eq : (box17503_9_gram527_right.bind (run row17503Orientation.signs 3 0x9041a0818031)) = box17503_9_gram529_run0 := by decide +kernel

private theorem box17503_9_gram529_run : box17503_9_gram527_right.bind (run row17503Orientation.signs 3 0x9041a0818031) = box17503_9_gram529_run0 :=
  box17503_9_gram529_run0_eq

private def box17503_9_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram529_run0 0 0 1 10 (135645544046627) false).map Grid.toRows)
private def box17503_9_gram529_left : Option (Grid 11) := box17503_9_gram529_leftRows.map Grid.ofRows
private theorem box17503_9_gram529_left_eq : splitChild? row17503Orientation.signs box17503_9_gram529_run0 0 0 1 10 (135645544046627) false = box17503_9_gram529_left := by decide +kernel

private def box17503_9_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram529_run0 0 0 1 10 (135645544046627) true).map Grid.toRows)
private def box17503_9_gram529_right : Option (Grid 11) := box17503_9_gram529_rightRows.map Grid.ofRows
private theorem box17503_9_gram529_right_eq : splitChild? row17503Orientation.signs box17503_9_gram529_run0 0 0 1 10 (135645544046627) true = box17503_9_gram529_right := by decide +kernel

private def box17503_9_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram529_left.bind (run row17503Orientation.signs 8 0x408184a095809084408184a0408184a050a8a081))).map Grid.toRows)
private def box17503_9_gram530_run0 : Option (Grid 11) := box17503_9_gram530_run0Rows.map Grid.ofRows
private theorem box17503_9_gram530_run0_eq : (box17503_9_gram529_left.bind (run row17503Orientation.signs 8 0x408184a095809084408184a0408184a050a8a081)) = box17503_9_gram530_run0 := by decide +kernel

private def box17503_9_gram530_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram530_run0.bind (run row17503Orientation.signs 2 0x408184a0))).map Grid.toRows)
private def box17503_9_gram530_run8 : Option (Grid 11) := box17503_9_gram530_run8Rows.map Grid.ofRows
private theorem box17503_9_gram530_run8_eq : (box17503_9_gram530_run0.bind (run row17503Orientation.signs 2 0x408184a0)) = box17503_9_gram530_run8 := by decide +kernel

private theorem box17503_9_gram530_run : box17503_9_gram529_left.bind (run row17503Orientation.signs 10 0x408184a095809084408184a0408184a050a8a081) = box17503_9_gram530_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x408184a095809084408184a0408184a050a8a081 box17503_9_gram530_run0_eq (box17503_9_gram530_run8_eq)

private def box17503_9_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram530_run8 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram530_left : Option (Grid 11) := box17503_9_gram530_leftRows.map Grid.ofRows
private theorem box17503_9_gram530_left_eq : splitChild? row17503Orientation.signs box17503_9_gram530_run8 0 0 8 10 (-110497207829158) false = box17503_9_gram530_left := by decide +kernel

private def box17503_9_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram530_run8 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram530_right : Option (Grid 11) := box17503_9_gram530_rightRows.map Grid.ofRows
private theorem box17503_9_gram530_right_eq : splitChild? row17503Orientation.signs box17503_9_gram530_run8 0 0 8 10 (-110497207829158) true = box17503_9_gram530_right := by decide +kernel

private def box17503_9_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram530_left.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a285728597819271725182a0215075a8519872969184718350a297a187a192a1a9819781a25184a051a850a8519882a5918487a3a381408184a0))).map Grid.toRows)
private def box17503_9_gram531_run0 : Option (Grid 11) := box17503_9_gram531_run0Rows.map Grid.ofRows
private theorem box17503_9_gram531_run0_eq : (box17503_9_gram530_left.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a285728597819271725182a0215075a8519872969184718350a297a187a192a1a9819781a25184a051a850a8519882a5918487a3a381408184a0)) = box17503_9_gram531_run0 := by decide +kernel

private def box17503_9_gram531_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram531_run0.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a285728597819271725182a0215075a8519872969184718350a297a187a192a1a9819781a25184a051a8))).map Grid.toRows)
private def box17503_9_gram531_run8 : Option (Grid 11) := box17503_9_gram531_run8Rows.map Grid.ofRows
private theorem box17503_9_gram531_run8_eq : (box17503_9_gram531_run0.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a285728597819271725182a0215075a8519872969184718350a297a187a192a1a9819781a25184a051a8)) = box17503_9_gram531_run8 := by decide +kernel

private def box17503_9_gram531_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram531_run8.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a285728597819271725182a0215075a8519872969184718350a2))).map Grid.toRows)
private def box17503_9_gram531_run16 : Option (Grid 11) := box17503_9_gram531_run16Rows.map Grid.ofRows
private theorem box17503_9_gram531_run16_eq : (box17503_9_gram531_run8.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a285728597819271725182a0215075a8519872969184718350a2)) = box17503_9_gram531_run16 := by decide +kernel

private def box17503_9_gram531_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram531_run16.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a2857285978192717251))).map Grid.toRows)
private def box17503_9_gram531_run24 : Option (Grid 11) := box17503_9_gram531_run24Rows.map Grid.ofRows
private theorem box17503_9_gram531_run24_eq : (box17503_9_gram531_run16.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a2857285978192717251)) = box17503_9_gram531_run24 := by decide +kernel

private def box17503_9_gram531_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram531_run24.bind (run row17503Orientation.signs 2 0x21a72197))).map Grid.toRows)
private def box17503_9_gram531_run32 : Option (Grid 11) := box17503_9_gram531_run32Rows.map Grid.ofRows
private theorem box17503_9_gram531_run32_eq : (box17503_9_gram531_run24.bind (run row17503Orientation.signs 2 0x21a72197)) = box17503_9_gram531_run32 := by decide +kernel

private theorem box17503_9_gram531_run : box17503_9_gram530_left.bind (run row17503Orientation.signs 34 0x21a72197a28772969276a285728597819271725182a0215075a8519872969184718350a297a187a192a1a9819781a25184a051a850a8519882a5918487a3a381408184a0) = box17503_9_gram531_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x21a72197a28772969276a285728597819271725182a0215075a8519872969184718350a297a187a192a1a9819781a25184a051a850a8519882a5918487a3a381408184a0 box17503_9_gram531_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x21a72197a28772969276a285728597819271725182a0215075a8519872969184718350a297a187a192a1a9819781a25184a051a8 box17503_9_gram531_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x21a72197a28772969276a285728597819271725182a0215075a8519872969184718350a2 box17503_9_gram531_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x21a72197a28772969276a2857285978192717251 box17503_9_gram531_run24_eq (box17503_9_gram531_run32_eq))))

def box17503_9_gram531 : Tree 11 := .close 34 0x21a72197a28772969276a285728597819271725182a0215075a8519872969184718350a297a187a192a1a9819781a25184a051a850a8519882a5918487a3a381408184a0
private theorem box17503_9_gram531_checked : box17503_9_gram531.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram530_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram531_run (by decide +kernel)

private def box17503_9_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram530_right.bind (run row17503Orientation.signs 8 0x809490524081923132a021303210a2859384918482a14381a25184a021a0215051a850a8519850a2a381a081408184a0))).map Grid.toRows)
private def box17503_9_gram532_run0 : Option (Grid 11) := box17503_9_gram532_run0Rows.map Grid.ofRows
private theorem box17503_9_gram532_run0_eq : (box17503_9_gram530_right.bind (run row17503Orientation.signs 8 0x809490524081923132a021303210a2859384918482a14381a25184a021a0215051a850a8519850a2a381a081408184a0)) = box17503_9_gram532_run0 := by decide +kernel

private def box17503_9_gram532_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram532_run0.bind (run row17503Orientation.signs 8 0x809490524081923132a021303210a2859384918482a14381a25184a021a02150))).map Grid.toRows)
private def box17503_9_gram532_run8 : Option (Grid 11) := box17503_9_gram532_run8Rows.map Grid.ofRows
private theorem box17503_9_gram532_run8_eq : (box17503_9_gram532_run0.bind (run row17503Orientation.signs 8 0x809490524081923132a021303210a2859384918482a14381a25184a021a02150)) = box17503_9_gram532_run8 := by decide +kernel

private def box17503_9_gram532_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram532_run8.bind (run row17503Orientation.signs 8 0x809490524081923132a021303210a285))).map Grid.toRows)
private def box17503_9_gram532_run16 : Option (Grid 11) := box17503_9_gram532_run16Rows.map Grid.ofRows
private theorem box17503_9_gram532_run16_eq : (box17503_9_gram532_run8.bind (run row17503Orientation.signs 8 0x809490524081923132a021303210a285)) = box17503_9_gram532_run16 := by decide +kernel

private theorem box17503_9_gram532_run : box17503_9_gram530_right.bind (run row17503Orientation.signs 24 0x809490524081923132a021303210a2859384918482a14381a25184a021a0215051a850a8519850a2a381a081408184a0) = box17503_9_gram532_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x809490524081923132a021303210a2859384918482a14381a25184a021a0215051a850a8519850a2a381a081408184a0 box17503_9_gram532_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x809490524081923132a021303210a2859384918482a14381a25184a021a02150 box17503_9_gram532_run8_eq (box17503_9_gram532_run16_eq))

def box17503_9_gram532 : Tree 11 := .close 24 0x809490524081923132a021303210a2859384918482a14381a25184a021a0215051a850a8519850a2a381a081408184a0
private theorem box17503_9_gram532_checked : box17503_9_gram532.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram530_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram532_run (by decide +kernel)

def box17503_9_gram530 : Tree 11 := .split 10 0x408184a095809084408184a0408184a050a8a081 8 10 (-110497207829158) box17503_9_gram531 box17503_9_gram532
private theorem box17503_9_gram530_checked : box17503_9_gram530.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram529_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram530_run box17503_9_gram530_left_eq box17503_9_gram530_right_eq box17503_9_gram531_checked box17503_9_gram532_checked

private def box17503_9_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram529_right.bind (run row17503Orientation.signs 7 0x9580908484a0408184a050a8a041))).map Grid.toRows)
private def box17503_9_gram533_run0 : Option (Grid 11) := box17503_9_gram533_run0Rows.map Grid.ofRows
private theorem box17503_9_gram533_run0_eq : (box17503_9_gram529_right.bind (run row17503Orientation.signs 7 0x9580908484a0408184a050a8a041)) = box17503_9_gram533_run0 := by decide +kernel

private theorem box17503_9_gram533_run : box17503_9_gram529_right.bind (run row17503Orientation.signs 7 0x9580908484a0408184a050a8a041) = box17503_9_gram533_run0 :=
  box17503_9_gram533_run0_eq

private def box17503_9_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram533_run0 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram533_left : Option (Grid 11) := box17503_9_gram533_leftRows.map Grid.ofRows
private theorem box17503_9_gram533_left_eq : splitChild? row17503Orientation.signs box17503_9_gram533_run0 0 0 8 10 (-110497207829158) false = box17503_9_gram533_left := by decide +kernel

private def box17503_9_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram533_run0 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram533_right : Option (Grid 11) := box17503_9_gram533_rightRows.map Grid.ofRows
private theorem box17503_9_gram533_right_eq : splitChild? row17503Orientation.signs box17503_9_gram533_run0 0 0 8 10 (-110497207829158) true = box17503_9_gram533_right := by decide +kernel

private def box17503_9_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram533_left.bind (run row17503Orientation.signs 8 0xa25151989184605284a0958051a850a8519882a59084408184a0))).map Grid.toRows)
private def box17503_9_gram534_run0 : Option (Grid 11) := box17503_9_gram534_run0Rows.map Grid.ofRows
private theorem box17503_9_gram534_run0_eq : (box17503_9_gram533_left.bind (run row17503Orientation.signs 8 0xa25151989184605284a0958051a850a8519882a59084408184a0)) = box17503_9_gram534_run0 := by decide +kernel

private def box17503_9_gram534_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram534_run0.bind (run row17503Orientation.signs 5 0xa25151989184605284a0))).map Grid.toRows)
private def box17503_9_gram534_run8 : Option (Grid 11) := box17503_9_gram534_run8Rows.map Grid.ofRows
private theorem box17503_9_gram534_run8_eq : (box17503_9_gram534_run0.bind (run row17503Orientation.signs 5 0xa25151989184605284a0)) = box17503_9_gram534_run8 := by decide +kernel

private theorem box17503_9_gram534_run : box17503_9_gram533_left.bind (run row17503Orientation.signs 13 0xa25151989184605284a0958051a850a8519882a59084408184a0) = box17503_9_gram534_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa25151989184605284a0958051a850a8519882a59084408184a0 box17503_9_gram534_run0_eq (box17503_9_gram534_run8_eq)

private def box17503_9_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram534_run8 0 0 1 8 (88763285067495) false).map Grid.toRows)
private def box17503_9_gram534_left : Option (Grid 11) := box17503_9_gram534_leftRows.map Grid.ofRows
private theorem box17503_9_gram534_left_eq : splitChild? row17503Orientation.signs box17503_9_gram534_run8 0 0 1 8 (88763285067495) false = box17503_9_gram534_left := by decide +kernel

private def box17503_9_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram534_run8 0 0 1 8 (88763285067495) true).map Grid.toRows)
private def box17503_9_gram534_right : Option (Grid 11) := box17503_9_gram534_rightRows.map Grid.ofRows
private theorem box17503_9_gram534_right_eq : splitChild? row17503Orientation.signs box17503_9_gram534_run8 0 0 1 8 (88763285067495) true = box17503_9_gram534_right := by decide +kernel

private def box17503_9_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram534_left.bind (run row17503Orientation.signs 8 0x905292a1a981a2819081a25182a0218051a89184a0818031))).map Grid.toRows)
private def box17503_9_gram535_run0 : Option (Grid 11) := box17503_9_gram535_run0Rows.map Grid.ofRows
private theorem box17503_9_gram535_run0_eq : (box17503_9_gram534_left.bind (run row17503Orientation.signs 8 0x905292a1a981a2819081a25182a0218051a89184a0818031)) = box17503_9_gram535_run0 := by decide +kernel

private def box17503_9_gram535_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram535_run0.bind (run row17503Orientation.signs 4 0x905292a1a981a281))).map Grid.toRows)
private def box17503_9_gram535_run8 : Option (Grid 11) := box17503_9_gram535_run8Rows.map Grid.ofRows
private theorem box17503_9_gram535_run8_eq : (box17503_9_gram535_run0.bind (run row17503Orientation.signs 4 0x905292a1a981a281)) = box17503_9_gram535_run8 := by decide +kernel

private theorem box17503_9_gram535_run : box17503_9_gram534_left.bind (run row17503Orientation.signs 12 0x905292a1a981a2819081a25182a0218051a89184a0818031) = box17503_9_gram535_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x905292a1a981a2819081a25182a0218051a89184a0818031 box17503_9_gram535_run0_eq (box17503_9_gram535_run8_eq)

def box17503_9_gram535 : Tree 11 := .close 12 0x905292a1a981a2819081a25182a0218051a89184a0818031
private theorem box17503_9_gram535_checked : box17503_9_gram535.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram534_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram535_run (by decide +kernel)

private def box17503_9_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram534_right.bind (run row17503Orientation.signs 8 0x806486926092905292a182a1a281a25182a064802180215051989184a981a081908140818031))).map Grid.toRows)
private def box17503_9_gram536_run0 : Option (Grid 11) := box17503_9_gram536_run0Rows.map Grid.ofRows
private theorem box17503_9_gram536_run0_eq : (box17503_9_gram534_right.bind (run row17503Orientation.signs 8 0x806486926092905292a182a1a281a25182a064802180215051989184a981a081908140818031)) = box17503_9_gram536_run0 := by decide +kernel

private def box17503_9_gram536_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram536_run0.bind (run row17503Orientation.signs 8 0x806486926092905292a182a1a281a25182a064802180))).map Grid.toRows)
private def box17503_9_gram536_run8 : Option (Grid 11) := box17503_9_gram536_run8Rows.map Grid.ofRows
private theorem box17503_9_gram536_run8_eq : (box17503_9_gram536_run0.bind (run row17503Orientation.signs 8 0x806486926092905292a182a1a281a25182a064802180)) = box17503_9_gram536_run8 := by decide +kernel

private def box17503_9_gram536_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram536_run8.bind (run row17503Orientation.signs 3 0x806486926092))).map Grid.toRows)
private def box17503_9_gram536_run16 : Option (Grid 11) := box17503_9_gram536_run16Rows.map Grid.ofRows
private theorem box17503_9_gram536_run16_eq : (box17503_9_gram536_run8.bind (run row17503Orientation.signs 3 0x806486926092)) = box17503_9_gram536_run16 := by decide +kernel

private theorem box17503_9_gram536_run : box17503_9_gram534_right.bind (run row17503Orientation.signs 19 0x806486926092905292a182a1a281a25182a064802180215051989184a981a081908140818031) = box17503_9_gram536_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x806486926092905292a182a1a281a25182a064802180215051989184a981a081908140818031 box17503_9_gram536_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x806486926092905292a182a1a281a25182a064802180 box17503_9_gram536_run8_eq (box17503_9_gram536_run16_eq))

def box17503_9_gram536 : Tree 11 := .close 19 0x806486926092905292a182a1a281a25182a064802180215051989184a981a081908140818031
private theorem box17503_9_gram536_checked : box17503_9_gram536.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram534_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram536_run (by decide +kernel)

def box17503_9_gram534 : Tree 11 := .split 13 0xa25151989184605284a0958051a850a8519882a59084408184a0 1 8 (88763285067495) box17503_9_gram535 box17503_9_gram536
private theorem box17503_9_gram534_checked : box17503_9_gram534.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram533_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram534_run box17503_9_gram534_left_eq box17503_9_gram534_right_eq box17503_9_gram535_checked box17503_9_gram536_checked

private def box17503_9_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram533_right.bind (run row17503Orientation.signs 8 0x905292a1a98121a0a2859184908484a082a04081a25151a85198a081))).map Grid.toRows)
private def box17503_9_gram537_run0 : Option (Grid 11) := box17503_9_gram537_run0Rows.map Grid.ofRows
private theorem box17503_9_gram537_run0_eq : (box17503_9_gram533_right.bind (run row17503Orientation.signs 8 0x905292a1a98121a0a2859184908484a082a04081a25151a85198a081)) = box17503_9_gram537_run0 := by decide +kernel

private def box17503_9_gram537_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram537_run0.bind (run row17503Orientation.signs 6 0x905292a1a98121a0a2859184))).map Grid.toRows)
private def box17503_9_gram537_run8 : Option (Grid 11) := box17503_9_gram537_run8Rows.map Grid.ofRows
private theorem box17503_9_gram537_run8_eq : (box17503_9_gram537_run0.bind (run row17503Orientation.signs 6 0x905292a1a98121a0a2859184)) = box17503_9_gram537_run8 := by decide +kernel

private theorem box17503_9_gram537_run : box17503_9_gram533_right.bind (run row17503Orientation.signs 14 0x905292a1a98121a0a2859184908484a082a04081a25151a85198a081) = box17503_9_gram537_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x905292a1a98121a0a2859184908484a082a04081a25151a85198a081 box17503_9_gram537_run0_eq (box17503_9_gram537_run8_eq)

def box17503_9_gram537 : Tree 11 := .close 14 0x905292a1a98121a0a2859184908484a082a04081a25151a85198a081
private theorem box17503_9_gram537_checked : box17503_9_gram537.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram533_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram537_run (by decide +kernel)

def box17503_9_gram533 : Tree 11 := .split 7 0x9580908484a0408184a050a8a041 8 10 (-110497207829158) box17503_9_gram534 box17503_9_gram537
private theorem box17503_9_gram533_checked : box17503_9_gram533.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram529_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram533_run box17503_9_gram533_left_eq box17503_9_gram533_right_eq box17503_9_gram534_checked box17503_9_gram537_checked

def box17503_9_gram529 : Tree 11 := .split 3 0x9041a0818031 1 10 (135645544046627) box17503_9_gram530 box17503_9_gram533
private theorem box17503_9_gram529_checked : box17503_9_gram529.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram527_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram529_run box17503_9_gram529_left_eq box17503_9_gram529_right_eq box17503_9_gram530_checked box17503_9_gram533_checked

def box17503_9_gram527 : Tree 11 := .split 3 0xa041408184a1 1 8 (76568496231627) box17503_9_gram528 box17503_9_gram529
private theorem box17503_9_gram527_checked : box17503_9_gram527.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram523_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram527_run box17503_9_gram527_left_eq box17503_9_gram527_right_eq box17503_9_gram528_checked box17503_9_gram529_checked

def box17503_9_gram523 : Tree 11 := .split 1 0x91a4 8 10 (-123071375937893) box17503_9_gram524 box17503_9_gram527
private theorem box17503_9_gram523_checked : box17503_9_gram523.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram513_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram523_run box17503_9_gram523_left_eq box17503_9_gram523_right_eq box17503_9_gram524_checked box17503_9_gram527_checked

def box17503_9_gram513 : Tree 11 := .split 0 0x0 1 10 (123071375937892) box17503_9_gram514 box17503_9_gram523
private theorem box17503_9_gram513_checked : box17503_9_gram513.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram509_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram513_run box17503_9_gram513_left_eq box17503_9_gram513_right_eq box17503_9_gram514_checked box17503_9_gram523_checked

def box17503_9_gram509 : Tree 11 := .split 0 0x0 1 8 (52178918559892) box17503_9_gram510 box17503_9_gram513
theorem box17503_9_gram509_checked : box17503_9_gram509.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram483_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram509_run box17503_9_gram509_left_eq box17503_9_gram509_right_eq box17503_9_gram510_checked box17503_9_gram513_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
