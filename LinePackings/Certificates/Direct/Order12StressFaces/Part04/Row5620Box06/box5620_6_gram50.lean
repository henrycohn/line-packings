module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box06.Bounds

/-! # Gram checks for row 5620 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram0_right.bind (run row5620Orientation.signs 8 0x2130321082639362506260323261213032103261213032103261213032109162326121303210))).map Grid.toRows)
private def box5620_6_gram50_run0 : Option (Grid 12) := box5620_6_gram50_run0Rows.map Grid.ofRows
private theorem box5620_6_gram50_run0_eq : (box5620_6_gram0_right.bind (run row5620Orientation.signs 8 0x2130321082639362506260323261213032103261213032103261213032109162326121303210)) = box5620_6_gram50_run0 := by decide +kernel

private def box5620_6_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram50_run0.bind (run row5620Orientation.signs 8 0x21303210826393625062603232612130321032612130))).map Grid.toRows)
private def box5620_6_gram50_run8 : Option (Grid 12) := box5620_6_gram50_run8Rows.map Grid.ofRows
private theorem box5620_6_gram50_run8_eq : (box5620_6_gram50_run0.bind (run row5620Orientation.signs 8 0x21303210826393625062603232612130321032612130)) = box5620_6_gram50_run8 := by decide +kernel

private def box5620_6_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram50_run8.bind (run row5620Orientation.signs 3 0x213032108263))).map Grid.toRows)
private def box5620_6_gram50_run16 : Option (Grid 12) := box5620_6_gram50_run16Rows.map Grid.ofRows
private theorem box5620_6_gram50_run16_eq : (box5620_6_gram50_run8.bind (run row5620Orientation.signs 3 0x213032108263)) = box5620_6_gram50_run16 := by decide +kernel

private theorem box5620_6_gram50_run : box5620_6_gram0_right.bind (run row5620Orientation.signs 19 0x2130321082639362506260323261213032103261213032103261213032109162326121303210) = box5620_6_gram50_run16 :=
  run_from_eq row5620Orientation.signs 8 11 0x2130321082639362506260323261213032103261213032103261213032109162326121303210 box5620_6_gram50_run0_eq (run_from_eq row5620Orientation.signs 8 3 0x21303210826393625062603232612130321032612130 box5620_6_gram50_run8_eq (box5620_6_gram50_run16_eq))

private def box5620_6_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram50_run16 0 0 1 9 (106375399239183) false).map Grid.toRows)
private def box5620_6_gram50_left : Option (Grid 12) := box5620_6_gram50_leftRows.map Grid.ofRows
private theorem box5620_6_gram50_left_eq : splitChild? row5620Orientation.signs box5620_6_gram50_run16 0 0 1 9 (106375399239183) false = box5620_6_gram50_left := by decide +kernel

private def box5620_6_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram50_run16 0 0 1 9 (106375399239183) true).map Grid.toRows)
private def box5620_6_gram50_right : Option (Grid 12) := box5620_6_gram50_rightRows.map Grid.ofRows
private theorem box5620_6_gram50_right_eq : splitChild? row5620Orientation.signs box5620_6_gram50_run16 0 0 1 9 (106375399239183) true = box5620_6_gram50_right := by decide +kernel

private theorem box5620_6_gram51_run : box5620_6_gram50_left.bind (run row5620Orientation.signs 0 0x0) = box5620_6_gram50_left :=
  run_from_zero row5620Orientation.signs 0 box5620_6_gram50_left

private def box5620_6_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram50_left 0 0 3 9 (-127742550074850) false).map Grid.toRows)
private def box5620_6_gram51_left : Option (Grid 12) := box5620_6_gram51_leftRows.map Grid.ofRows
private theorem box5620_6_gram51_left_eq : splitChild? row5620Orientation.signs box5620_6_gram50_left 0 0 3 9 (-127742550074850) false = box5620_6_gram51_left := by decide +kernel

private def box5620_6_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram50_left 0 0 3 9 (-127742550074850) true).map Grid.toRows)
private def box5620_6_gram51_right : Option (Grid 12) := box5620_6_gram51_rightRows.map Grid.ofRows
private theorem box5620_6_gram51_right_eq : splitChild? row5620Orientation.signs box5620_6_gram50_left 0 0 3 9 (-127742550074850) true = box5620_6_gram51_right := by decide +kernel

private def box5620_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram51_left.bind (run row5620Orientation.signs 3 0x726390739843))).map Grid.toRows)
private def box5620_6_gram52_run0 : Option (Grid 12) := box5620_6_gram52_run0Rows.map Grid.ofRows
private theorem box5620_6_gram52_run0_eq : (box5620_6_gram51_left.bind (run row5620Orientation.signs 3 0x726390739843)) = box5620_6_gram52_run0 := by decide +kernel

private theorem box5620_6_gram52_run : box5620_6_gram51_left.bind (run row5620Orientation.signs 3 0x726390739843) = box5620_6_gram52_run0 :=
  box5620_6_gram52_run0_eq

private def box5620_6_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram52_run0 0 0 7 9 (-66641564686245) false).map Grid.toRows)
private def box5620_6_gram52_left : Option (Grid 12) := box5620_6_gram52_leftRows.map Grid.ofRows
private theorem box5620_6_gram52_left_eq : splitChild? row5620Orientation.signs box5620_6_gram52_run0 0 0 7 9 (-66641564686245) false = box5620_6_gram52_left := by decide +kernel

private def box5620_6_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram52_run0 0 0 7 9 (-66641564686245) true).map Grid.toRows)
private def box5620_6_gram52_right : Option (Grid 12) := box5620_6_gram52_rightRows.map Grid.ofRows
private theorem box5620_6_gram52_right_eq : splitChild? row5620Orientation.signs box5620_6_gram52_run0 0 0 7 9 (-66641564686245) true = box5620_6_gram52_right := by decide +kernel

private theorem box5620_6_gram53_run : box5620_6_gram52_left.bind (run row5620Orientation.signs 0 0x0) = box5620_6_gram52_left :=
  run_from_zero row5620Orientation.signs 0 box5620_6_gram52_left

private def box5620_6_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram52_left 0 0 1 9 (63219753662580) false).map Grid.toRows)
private def box5620_6_gram53_left : Option (Grid 12) := box5620_6_gram53_leftRows.map Grid.ofRows
private theorem box5620_6_gram53_left_eq : splitChild? row5620Orientation.signs box5620_6_gram52_left 0 0 1 9 (63219753662580) false = box5620_6_gram53_left := by decide +kernel

private def box5620_6_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram52_left 0 0 1 9 (63219753662580) true).map Grid.toRows)
private def box5620_6_gram53_right : Option (Grid 12) := box5620_6_gram53_rightRows.map Grid.ofRows
private theorem box5620_6_gram53_right_eq : splitChild? row5620Orientation.signs box5620_6_gram52_left 0 0 1 9 (63219753662580) true = box5620_6_gram53_right := by decide +kernel

private theorem box5620_6_gram54_run : box5620_6_gram53_left.bind (run row5620Orientation.signs 0 0x0) = box5620_6_gram53_left :=
  run_from_zero row5620Orientation.signs 0 box5620_6_gram53_left

private def box5620_6_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram53_left 0 0 3 9 (-167058242280947) false).map Grid.toRows)
private def box5620_6_gram54_left : Option (Grid 12) := box5620_6_gram54_leftRows.map Grid.ofRows
private theorem box5620_6_gram54_left_eq : splitChild? row5620Orientation.signs box5620_6_gram53_left 0 0 3 9 (-167058242280947) false = box5620_6_gram54_left := by decide +kernel

private def box5620_6_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram53_left 0 0 3 9 (-167058242280947) true).map Grid.toRows)
private def box5620_6_gram54_right : Option (Grid 12) := box5620_6_gram54_rightRows.map Grid.ofRows
private theorem box5620_6_gram54_right_eq : splitChild? row5620Orientation.signs box5620_6_gram53_left 0 0 3 9 (-167058242280947) true = box5620_6_gram54_right := by decide +kernel

private def box5620_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram54_left.bind (run row5620Orientation.signs 5 0x50626097769390739063))).map Grid.toRows)
private def box5620_6_gram55_run0 : Option (Grid 12) := box5620_6_gram55_run0Rows.map Grid.ofRows
private theorem box5620_6_gram55_run0_eq : (box5620_6_gram54_left.bind (run row5620Orientation.signs 5 0x50626097769390739063)) = box5620_6_gram55_run0 := by decide +kernel

private theorem box5620_6_gram55_run : box5620_6_gram54_left.bind (run row5620Orientation.signs 5 0x50626097769390739063) = box5620_6_gram55_run0 :=
  box5620_6_gram55_run0_eq

private def box5620_6_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram55_run0 0 0 7 9 (-90090105340507) false).map Grid.toRows)
private def box5620_6_gram55_left : Option (Grid 12) := box5620_6_gram55_leftRows.map Grid.ofRows
private theorem box5620_6_gram55_left_eq : splitChild? row5620Orientation.signs box5620_6_gram55_run0 0 0 7 9 (-90090105340507) false = box5620_6_gram55_left := by decide +kernel

private def box5620_6_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram55_run0 0 0 7 9 (-90090105340507) true).map Grid.toRows)
private def box5620_6_gram55_right : Option (Grid 12) := box5620_6_gram55_rightRows.map Grid.ofRows
private theorem box5620_6_gram55_right_eq : splitChild? row5620Orientation.signs box5620_6_gram55_run0 0 0 7 9 (-90090105340507) true = box5620_6_gram55_right := by decide +kernel

private def box5620_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram55_left.bind (run row5620Orientation.signs 8 0xa295a173a06395a2a697a397a297719676937290))).map Grid.toRows)
private def box5620_6_gram56_run0 : Option (Grid 12) := box5620_6_gram56_run0Rows.map Grid.ofRows
private theorem box5620_6_gram56_run0_eq : (box5620_6_gram55_left.bind (run row5620Orientation.signs 8 0xa295a173a06395a2a697a397a297719676937290)) = box5620_6_gram56_run0 := by decide +kernel

private def box5620_6_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram56_run0.bind (run row5620Orientation.signs 2 0xa295a173))).map Grid.toRows)
private def box5620_6_gram56_run8 : Option (Grid 12) := box5620_6_gram56_run8Rows.map Grid.ofRows
private theorem box5620_6_gram56_run8_eq : (box5620_6_gram56_run0.bind (run row5620Orientation.signs 2 0xa295a173)) = box5620_6_gram56_run8 := by decide +kernel

private theorem box5620_6_gram56_run : box5620_6_gram55_left.bind (run row5620Orientation.signs 10 0xa295a173a06395a2a697a397a297719676937290) = box5620_6_gram56_run8 :=
  run_from_eq row5620Orientation.signs 8 2 0xa295a173a06395a2a697a397a297719676937290 box5620_6_gram56_run0_eq (box5620_6_gram56_run8_eq)

private def box5620_6_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram56_run8 0 0 3 9 (-186716088383995) false).map Grid.toRows)
private def box5620_6_gram56_left : Option (Grid 12) := box5620_6_gram56_leftRows.map Grid.ofRows
private theorem box5620_6_gram56_left_eq : splitChild? row5620Orientation.signs box5620_6_gram56_run8 0 0 3 9 (-186716088383995) false = box5620_6_gram56_left := by decide +kernel

private def box5620_6_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram56_run8 0 0 3 9 (-186716088383995) true).map Grid.toRows)
private def box5620_6_gram56_right : Option (Grid 12) := box5620_6_gram56_rightRows.map Grid.ofRows
private theorem box5620_6_gram56_right_eq : splitChild? row5620Orientation.signs box5620_6_gram56_run8 0 0 3 9 (-186716088383995) true = box5620_6_gram56_right := by decide +kernel

private def box5620_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram56_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_6_gram57_run0 : Option (Grid 12) := box5620_6_gram57_run0Rows.map Grid.ofRows
private theorem box5620_6_gram57_run0_eq : (box5620_6_gram56_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_6_gram57_run0 := by decide +kernel

private theorem box5620_6_gram57_run : box5620_6_gram56_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_6_gram57_run0 :=
  box5620_6_gram57_run0_eq

def box5620_6_gram57 : Tree 12 := .close 1 0x9031
private theorem box5620_6_gram57_checked : box5620_6_gram57.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram56_left = true :=
  Tree.checkToFrom_close_eq box5620_6_gram57_run (by decide +kernel)

private def box5620_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram56_right.bind (run row5620Orientation.signs 8 0x90a550a2a0929572a0729261759072909270213032a7a29772a5a29595a250a2a092a2919261759072902190a176a29595a2a29192612190a697a397a097a176769391739063))).map Grid.toRows)
private def box5620_6_gram58_run0 : Option (Grid 12) := box5620_6_gram58_run0Rows.map Grid.ofRows
private theorem box5620_6_gram58_run0_eq : (box5620_6_gram56_right.bind (run row5620Orientation.signs 8 0x90a550a2a0929572a0729261759072909270213032a7a29772a5a29595a250a2a092a2919261759072902190a176a29595a2a29192612190a697a397a097a176769391739063)) = box5620_6_gram58_run0 := by decide +kernel

private def box5620_6_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram58_run0.bind (run row5620Orientation.signs 8 0x90a550a2a0929572a0729261759072909270213032a7a29772a5a29595a250a2a092a2919261759072902190a176a29595a2a2919261))).map Grid.toRows)
private def box5620_6_gram58_run8 : Option (Grid 12) := box5620_6_gram58_run8Rows.map Grid.ofRows
private theorem box5620_6_gram58_run8_eq : (box5620_6_gram58_run0.bind (run row5620Orientation.signs 8 0x90a550a2a0929572a0729261759072909270213032a7a29772a5a29595a250a2a092a2919261759072902190a176a29595a2a2919261)) = box5620_6_gram58_run8 := by decide +kernel

private def box5620_6_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram58_run8.bind (run row5620Orientation.signs 8 0x90a550a2a0929572a0729261759072909270213032a7a29772a5a29595a250a2a092a2919261))).map Grid.toRows)
private def box5620_6_gram58_run16 : Option (Grid 12) := box5620_6_gram58_run16Rows.map Grid.ofRows
private theorem box5620_6_gram58_run16_eq : (box5620_6_gram58_run8.bind (run row5620Orientation.signs 8 0x90a550a2a0929572a0729261759072909270213032a7a29772a5a29595a250a2a092a2919261)) = box5620_6_gram58_run16 := by decide +kernel

private def box5620_6_gram58_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram58_run16.bind (run row5620Orientation.signs 8 0x90a550a2a0929572a0729261759072909270213032a7))).map Grid.toRows)
private def box5620_6_gram58_run24 : Option (Grid 12) := box5620_6_gram58_run24Rows.map Grid.ofRows
private theorem box5620_6_gram58_run24_eq : (box5620_6_gram58_run16.bind (run row5620Orientation.signs 8 0x90a550a2a0929572a0729261759072909270213032a7)) = box5620_6_gram58_run24 := by decide +kernel

private def box5620_6_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram58_run24.bind (run row5620Orientation.signs 3 0x90a550a2a092))).map Grid.toRows)
private def box5620_6_gram58_run32 : Option (Grid 12) := box5620_6_gram58_run32Rows.map Grid.ofRows
private theorem box5620_6_gram58_run32_eq : (box5620_6_gram58_run24.bind (run row5620Orientation.signs 3 0x90a550a2a092)) = box5620_6_gram58_run32 := by decide +kernel

private theorem box5620_6_gram58_run : box5620_6_gram56_right.bind (run row5620Orientation.signs 35 0x90a550a2a0929572a0729261759072909270213032a7a29772a5a29595a250a2a092a2919261759072902190a176a29595a2a29192612190a697a397a097a176769391739063) = box5620_6_gram58_run32 :=
  run_from_eq row5620Orientation.signs 8 27 0x90a550a2a0929572a0729261759072909270213032a7a29772a5a29595a250a2a092a2919261759072902190a176a29595a2a29192612190a697a397a097a176769391739063 box5620_6_gram58_run0_eq (run_from_eq row5620Orientation.signs 8 19 0x90a550a2a0929572a0729261759072909270213032a7a29772a5a29595a250a2a092a2919261759072902190a176a29595a2a2919261 box5620_6_gram58_run8_eq (run_from_eq row5620Orientation.signs 8 11 0x90a550a2a0929572a0729261759072909270213032a7a29772a5a29595a250a2a092a2919261 box5620_6_gram58_run16_eq (run_from_eq row5620Orientation.signs 8 3 0x90a550a2a0929572a0729261759072909270213032a7 box5620_6_gram58_run24_eq (box5620_6_gram58_run32_eq))))

def box5620_6_gram58 : Tree 12 := .close 35 0x90a550a2a0929572a0729261759072909270213032a7a29772a5a29595a250a2a092a2919261759072902190a176a29595a2a29192612190a697a397a097a176769391739063
private theorem box5620_6_gram58_checked : box5620_6_gram58.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram56_right = true :=
  Tree.checkToFrom_close_eq box5620_6_gram58_run (by decide +kernel)

def box5620_6_gram56 : Tree 12 := .split 10 0xa295a173a06395a2a697a397a297719676937290 3 9 (-186716088383995) box5620_6_gram57 box5620_6_gram58
private theorem box5620_6_gram56_checked : box5620_6_gram56.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram55_left = true :=
  Tree.checkToFrom_split_eq box5620_6_gram56_run box5620_6_gram56_left_eq box5620_6_gram56_right_eq box5620_6_gram57_checked box5620_6_gram58_checked

private def box5620_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram55_right.bind (run row5620Orientation.signs 8 0x72a5759072909076a295769395a250929261219061309310a2976097976372909130907676939073))).map Grid.toRows)
private def box5620_6_gram59_run0 : Option (Grid 12) := box5620_6_gram59_run0Rows.map Grid.ofRows
private theorem box5620_6_gram59_run0_eq : (box5620_6_gram55_right.bind (run row5620Orientation.signs 8 0x72a5759072909076a295769395a250929261219061309310a2976097976372909130907676939073)) = box5620_6_gram59_run0 := by decide +kernel

private def box5620_6_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram59_run0.bind (run row5620Orientation.signs 8 0x72a5759072909076a295769395a250929261219061309310))).map Grid.toRows)
private def box5620_6_gram59_run8 : Option (Grid 12) := box5620_6_gram59_run8Rows.map Grid.ofRows
private theorem box5620_6_gram59_run8_eq : (box5620_6_gram59_run0.bind (run row5620Orientation.signs 8 0x72a5759072909076a295769395a250929261219061309310)) = box5620_6_gram59_run8 := by decide +kernel

private def box5620_6_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram59_run8.bind (run row5620Orientation.signs 4 0x72a5759072909076))).map Grid.toRows)
private def box5620_6_gram59_run16 : Option (Grid 12) := box5620_6_gram59_run16Rows.map Grid.ofRows
private theorem box5620_6_gram59_run16_eq : (box5620_6_gram59_run8.bind (run row5620Orientation.signs 4 0x72a5759072909076)) = box5620_6_gram59_run16 := by decide +kernel

private theorem box5620_6_gram59_run : box5620_6_gram55_right.bind (run row5620Orientation.signs 20 0x72a5759072909076a295769395a250929261219061309310a2976097976372909130907676939073) = box5620_6_gram59_run16 :=
  run_from_eq row5620Orientation.signs 8 12 0x72a5759072909076a295769395a250929261219061309310a2976097976372909130907676939073 box5620_6_gram59_run0_eq (run_from_eq row5620Orientation.signs 8 4 0x72a5759072909076a295769395a250929261219061309310 box5620_6_gram59_run8_eq (box5620_6_gram59_run16_eq))

def box5620_6_gram59 : Tree 12 := .close 20 0x72a5759072909076a295769395a250929261219061309310a2976097976372909130907676939073
private theorem box5620_6_gram59_checked : box5620_6_gram59.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram55_right = true :=
  Tree.checkToFrom_close_eq box5620_6_gram59_run (by decide +kernel)

def box5620_6_gram55 : Tree 12 := .split 5 0x50626097769390739063 7 9 (-90090105340507) box5620_6_gram56 box5620_6_gram59
private theorem box5620_6_gram55_checked : box5620_6_gram55.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram54_left = true :=
  Tree.checkToFrom_split_eq box5620_6_gram55_run box5620_6_gram55_left_eq box5620_6_gram55_right_eq box5620_6_gram56_checked box5620_6_gram59_checked

private def box5620_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram54_right.bind (run row5620Orientation.signs 3 0x719676939063))).map Grid.toRows)
private def box5620_6_gram60_run0 : Option (Grid 12) := box5620_6_gram60_run0Rows.map Grid.ofRows
private theorem box5620_6_gram60_run0_eq : (box5620_6_gram54_right.bind (run row5620Orientation.signs 3 0x719676939063)) = box5620_6_gram60_run0 := by decide +kernel

private theorem box5620_6_gram60_run : box5620_6_gram54_right.bind (run row5620Orientation.signs 3 0x719676939063) = box5620_6_gram60_run0 :=
  box5620_6_gram60_run0_eq

private def box5620_6_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram60_run0 0 0 7 9 (-89930292986378) false).map Grid.toRows)
private def box5620_6_gram60_left : Option (Grid 12) := box5620_6_gram60_leftRows.map Grid.ofRows
private theorem box5620_6_gram60_left_eq : splitChild? row5620Orientation.signs box5620_6_gram60_run0 0 0 7 9 (-89930292986378) false = box5620_6_gram60_left := by decide +kernel

private def box5620_6_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram60_run0 0 0 7 9 (-89930292986378) true).map Grid.toRows)
private def box5620_6_gram60_right : Option (Grid 12) := box5620_6_gram60_rightRows.map Grid.ofRows
private theorem box5620_6_gram60_right_eq : splitChild? row5620Orientation.signs box5620_6_gram60_run0 0 0 7 9 (-89930292986378) true = box5620_6_gram60_right := by decide +kernel

private def box5620_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram60_left.bind (run row5620Orientation.signs 4 0xa173a063a697a397))).map Grid.toRows)
private def box5620_6_gram61_run0 : Option (Grid 12) := box5620_6_gram61_run0Rows.map Grid.ofRows
private theorem box5620_6_gram61_run0_eq : (box5620_6_gram60_left.bind (run row5620Orientation.signs 4 0xa173a063a697a397)) = box5620_6_gram61_run0 := by decide +kernel

private theorem box5620_6_gram61_run : box5620_6_gram60_left.bind (run row5620Orientation.signs 4 0xa173a063a697a397) = box5620_6_gram61_run0 :=
  box5620_6_gram61_run0_eq

private def box5620_6_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram61_run0 0 0 1 9 (41641930874279) false).map Grid.toRows)
private def box5620_6_gram61_left : Option (Grid 12) := box5620_6_gram61_leftRows.map Grid.ofRows
private theorem box5620_6_gram61_left_eq : splitChild? row5620Orientation.signs box5620_6_gram61_run0 0 0 1 9 (41641930874279) false = box5620_6_gram61_left := by decide +kernel

private def box5620_6_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram61_run0 0 0 1 9 (41641930874279) true).map Grid.toRows)
private def box5620_6_gram61_right : Option (Grid 12) := box5620_6_gram61_rightRows.map Grid.ofRows
private theorem box5620_6_gram61_right_eq : splitChild? row5620Orientation.signs box5620_6_gram61_run0 0 0 1 9 (41641930874279) true = box5620_6_gram61_right := by decide +kernel

private def box5620_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram61_left.bind (run row5620Orientation.signs 8 0x32103297219772a5a2957293759095a250a2a29192612190a1977196a29595a2a2919261))).map Grid.toRows)
private def box5620_6_gram62_run0 : Option (Grid 12) := box5620_6_gram62_run0Rows.map Grid.ofRows
private theorem box5620_6_gram62_run0_eq : (box5620_6_gram61_left.bind (run row5620Orientation.signs 8 0x32103297219772a5a2957293759095a250a2a29192612190a1977196a29595a2a2919261)) = box5620_6_gram62_run0 := by decide +kernel

private def box5620_6_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram62_run0.bind (run row5620Orientation.signs 8 0x32103297219772a5a2957293759095a250a2a291))).map Grid.toRows)
private def box5620_6_gram62_run8 : Option (Grid 12) := box5620_6_gram62_run8Rows.map Grid.ofRows
private theorem box5620_6_gram62_run8_eq : (box5620_6_gram62_run0.bind (run row5620Orientation.signs 8 0x32103297219772a5a2957293759095a250a2a291)) = box5620_6_gram62_run8 := by decide +kernel

private def box5620_6_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram62_run8.bind (run row5620Orientation.signs 2 0x32103297))).map Grid.toRows)
private def box5620_6_gram62_run16 : Option (Grid 12) := box5620_6_gram62_run16Rows.map Grid.ofRows
private theorem box5620_6_gram62_run16_eq : (box5620_6_gram62_run8.bind (run row5620Orientation.signs 2 0x32103297)) = box5620_6_gram62_run16 := by decide +kernel

private theorem box5620_6_gram62_run : box5620_6_gram61_left.bind (run row5620Orientation.signs 18 0x32103297219772a5a2957293759095a250a2a29192612190a1977196a29595a2a2919261) = box5620_6_gram62_run16 :=
  run_from_eq row5620Orientation.signs 8 10 0x32103297219772a5a2957293759095a250a2a29192612190a1977196a29595a2a2919261 box5620_6_gram62_run0_eq (run_from_eq row5620Orientation.signs 8 2 0x32103297219772a5a2957293759095a250a2a291 box5620_6_gram62_run8_eq (box5620_6_gram62_run16_eq))

def box5620_6_gram62 : Tree 12 := .close 18 0x32103297219772a5a2957293759095a250a2a29192612190a1977196a29595a2a2919261
private theorem box5620_6_gram62_checked : box5620_6_gram62.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram61_left = true :=
  Tree.checkToFrom_close_eq box5620_6_gram62_run (by decide +kernel)

private theorem box5620_6_gram63_run : box5620_6_gram61_right.bind (run row5620Orientation.signs 0 0x0) = box5620_6_gram61_right :=
  run_from_zero row5620Orientation.signs 0 box5620_6_gram61_right

private def box5620_6_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram61_right 0 0 3 9 (-147400396177899) false).map Grid.toRows)
private def box5620_6_gram63_left : Option (Grid 12) := box5620_6_gram63_leftRows.map Grid.ofRows
private theorem box5620_6_gram63_left_eq : splitChild? row5620Orientation.signs box5620_6_gram61_right 0 0 3 9 (-147400396177899) false = box5620_6_gram63_left := by decide +kernel

private def box5620_6_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram61_right 0 0 3 9 (-147400396177899) true).map Grid.toRows)
private def box5620_6_gram63_right : Option (Grid 12) := box5620_6_gram63_rightRows.map Grid.ofRows
private theorem box5620_6_gram63_right_eq : splitChild? row5620Orientation.signs box5620_6_gram61_right 0 0 3 9 (-147400396177899) true = box5620_6_gram63_right := by decide +kernel

private def box5620_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram63_left.bind (run row5620Orientation.signs 8 0x32103296928621944283429182613261984143214290219081308396928642838062829198418130421032104083804380628291409180312190839681949073906398434391))).map Grid.toRows)
private def box5620_6_gram64_run0 : Option (Grid 12) := box5620_6_gram64_run0Rows.map Grid.ofRows
private theorem box5620_6_gram64_run0_eq : (box5620_6_gram63_left.bind (run row5620Orientation.signs 8 0x32103296928621944283429182613261984143214290219081308396928642838062829198418130421032104083804380628291409180312190839681949073906398434391)) = box5620_6_gram64_run0 := by decide +kernel

private def box5620_6_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram64_run0.bind (run row5620Orientation.signs 8 0x321032969286219442834291826132619841432142902190813083969286428380628291984181304210321040838043806282914091))).map Grid.toRows)
private def box5620_6_gram64_run8 : Option (Grid 12) := box5620_6_gram64_run8Rows.map Grid.ofRows
private theorem box5620_6_gram64_run8_eq : (box5620_6_gram64_run0.bind (run row5620Orientation.signs 8 0x321032969286219442834291826132619841432142902190813083969286428380628291984181304210321040838043806282914091)) = box5620_6_gram64_run8 := by decide +kernel

private def box5620_6_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram64_run8.bind (run row5620Orientation.signs 8 0x3210329692862194428342918261326198414321429021908130839692864283806282919841))).map Grid.toRows)
private def box5620_6_gram64_run16 : Option (Grid 12) := box5620_6_gram64_run16Rows.map Grid.ofRows
private theorem box5620_6_gram64_run16_eq : (box5620_6_gram64_run8.bind (run row5620Orientation.signs 8 0x3210329692862194428342918261326198414321429021908130839692864283806282919841)) = box5620_6_gram64_run16 := by decide +kernel

private def box5620_6_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram64_run16.bind (run row5620Orientation.signs 8 0x32103296928621944283429182613261984143214290))).map Grid.toRows)
private def box5620_6_gram64_run24 : Option (Grid 12) := box5620_6_gram64_run24Rows.map Grid.ofRows
private theorem box5620_6_gram64_run24_eq : (box5620_6_gram64_run16.bind (run row5620Orientation.signs 8 0x32103296928621944283429182613261984143214290)) = box5620_6_gram64_run24 := by decide +kernel

private def box5620_6_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram64_run24.bind (run row5620Orientation.signs 3 0x321032969286))).map Grid.toRows)
private def box5620_6_gram64_run32 : Option (Grid 12) := box5620_6_gram64_run32Rows.map Grid.ofRows
private theorem box5620_6_gram64_run32_eq : (box5620_6_gram64_run24.bind (run row5620Orientation.signs 3 0x321032969286)) = box5620_6_gram64_run32 := by decide +kernel

private theorem box5620_6_gram64_run : box5620_6_gram63_left.bind (run row5620Orientation.signs 35 0x32103296928621944283429182613261984143214290219081308396928642838062829198418130421032104083804380628291409180312190839681949073906398434391) = box5620_6_gram64_run32 :=
  run_from_eq row5620Orientation.signs 8 27 0x32103296928621944283429182613261984143214290219081308396928642838062829198418130421032104083804380628291409180312190839681949073906398434391 box5620_6_gram64_run0_eq (run_from_eq row5620Orientation.signs 8 19 0x321032969286219442834291826132619841432142902190813083969286428380628291984181304210321040838043806282914091 box5620_6_gram64_run8_eq (run_from_eq row5620Orientation.signs 8 11 0x3210329692862194428342918261326198414321429021908130839692864283806282919841 box5620_6_gram64_run16_eq (run_from_eq row5620Orientation.signs 8 3 0x32103296928621944283429182613261984143214290 box5620_6_gram64_run24_eq (box5620_6_gram64_run32_eq))))

def box5620_6_gram64 : Tree 12 := .close 35 0x32103296928621944283429182613261984143214290219081308396928642838062829198418130421032104083804380628291409180312190839681949073906398434391
private theorem box5620_6_gram64_checked : box5620_6_gram64.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram63_left = true :=
  Tree.checkToFrom_close_eq box5620_6_gram64_run (by decide +kernel)

private def box5620_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram63_right.bind (run row5620Orientation.signs 8 0x98428291429192819841982142308130213032108396329692868194428340838062983282914291438198418031813021303210839632969286819480629832829198418031213032108396819481629832829140912130329681949832))).map Grid.toRows)
private def box5620_6_gram65_run0 : Option (Grid 12) := box5620_6_gram65_run0Rows.map Grid.ofRows
private theorem box5620_6_gram65_run0_eq : (box5620_6_gram63_right.bind (run row5620Orientation.signs 8 0x98428291429192819841982142308130213032108396329692868194428340838062983282914291438198418031813021303210839632969286819480629832829198418031213032108396819481629832829140912130329681949832)) = box5620_6_gram65_run0 := by decide +kernel

private def box5620_6_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram65_run0.bind (run row5620Orientation.signs 8 0x984282914291928198419821423081302130321083963296928681944283408380629832829142914381984180318130213032108396329692868194806298328291984180312130321083968194))).map Grid.toRows)
private def box5620_6_gram65_run8 : Option (Grid 12) := box5620_6_gram65_run8Rows.map Grid.ofRows
private theorem box5620_6_gram65_run8_eq : (box5620_6_gram65_run0.bind (run row5620Orientation.signs 8 0x984282914291928198419821423081302130321083963296928681944283408380629832829142914381984180318130213032108396329692868194806298328291984180312130321083968194)) = box5620_6_gram65_run8 := by decide +kernel

private def box5620_6_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram65_run8.bind (run row5620Orientation.signs 8 0x9842829142919281984198214230813021303210839632969286819442834083806298328291429143819841803181302130321083963296928681948062))).map Grid.toRows)
private def box5620_6_gram65_run16 : Option (Grid 12) := box5620_6_gram65_run16Rows.map Grid.ofRows
private theorem box5620_6_gram65_run16_eq : (box5620_6_gram65_run8.bind (run row5620Orientation.signs 8 0x9842829142919281984198214230813021303210839632969286819442834083806298328291429143819841803181302130321083963296928681948062)) = box5620_6_gram65_run16 := by decide +kernel

private def box5620_6_gram65_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram65_run16.bind (run row5620Orientation.signs 8 0x98428291429192819841982142308130213032108396329692868194428340838062983282914291438198418031))).map Grid.toRows)
private def box5620_6_gram65_run24 : Option (Grid 12) := box5620_6_gram65_run24Rows.map Grid.ofRows
private theorem box5620_6_gram65_run24_eq : (box5620_6_gram65_run16.bind (run row5620Orientation.signs 8 0x98428291429192819841982142308130213032108396329692868194428340838062983282914291438198418031)) = box5620_6_gram65_run24 := by decide +kernel

private def box5620_6_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram65_run24.bind (run row5620Orientation.signs 8 0x984282914291928198419821423081302130321083963296928681944283))).map Grid.toRows)
private def box5620_6_gram65_run32 : Option (Grid 12) := box5620_6_gram65_run32Rows.map Grid.ofRows
private theorem box5620_6_gram65_run32_eq : (box5620_6_gram65_run24.bind (run row5620Orientation.signs 8 0x984282914291928198419821423081302130321083963296928681944283)) = box5620_6_gram65_run32 := by decide +kernel

private def box5620_6_gram65_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram65_run32.bind (run row5620Orientation.signs 7 0x9842829142919281984198214230))).map Grid.toRows)
private def box5620_6_gram65_run40 : Option (Grid 12) := box5620_6_gram65_run40Rows.map Grid.ofRows
private theorem box5620_6_gram65_run40_eq : (box5620_6_gram65_run32.bind (run row5620Orientation.signs 7 0x9842829142919281984198214230)) = box5620_6_gram65_run40 := by decide +kernel

private theorem box5620_6_gram65_run : box5620_6_gram63_right.bind (run row5620Orientation.signs 47 0x98428291429192819841982142308130213032108396329692868194428340838062983282914291438198418031813021303210839632969286819480629832829198418031213032108396819481629832829140912130329681949832) = box5620_6_gram65_run40 :=
  run_from_eq row5620Orientation.signs 8 39 0x98428291429192819841982142308130213032108396329692868194428340838062983282914291438198418031813021303210839632969286819480629832829198418031213032108396819481629832829140912130329681949832 box5620_6_gram65_run0_eq (run_from_eq row5620Orientation.signs 8 31 0x984282914291928198419821423081302130321083963296928681944283408380629832829142914381984180318130213032108396329692868194806298328291984180312130321083968194 box5620_6_gram65_run8_eq (run_from_eq row5620Orientation.signs 8 23 0x9842829142919281984198214230813021303210839632969286819442834083806298328291429143819841803181302130321083963296928681948062 box5620_6_gram65_run16_eq (run_from_eq row5620Orientation.signs 8 15 0x98428291429192819841982142308130213032108396329692868194428340838062983282914291438198418031 box5620_6_gram65_run24_eq (run_from_eq row5620Orientation.signs 8 7 0x984282914291928198419821423081302130321083963296928681944283 box5620_6_gram65_run32_eq (box5620_6_gram65_run40_eq)))))

def box5620_6_gram65 : Tree 12 := .close 47 0x98428291429192819841982142308130213032108396329692868194428340838062983282914291438198418031813021303210839632969286819480629832829198418031213032108396819481629832829140912130329681949832
private theorem box5620_6_gram65_checked : box5620_6_gram65.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram63_right = true :=
  Tree.checkToFrom_close_eq box5620_6_gram65_run (by decide +kernel)

def box5620_6_gram63 : Tree 12 := .split 0 0x0 3 9 (-147400396177899) box5620_6_gram64 box5620_6_gram65
private theorem box5620_6_gram63_checked : box5620_6_gram63.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram61_right = true :=
  Tree.checkToFrom_split_eq box5620_6_gram63_run box5620_6_gram63_left_eq box5620_6_gram63_right_eq box5620_6_gram64_checked box5620_6_gram65_checked

def box5620_6_gram61 : Tree 12 := .split 4 0xa173a063a697a397 1 9 (41641930874279) box5620_6_gram62 box5620_6_gram63
private theorem box5620_6_gram61_checked : box5620_6_gram61.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram60_left = true :=
  Tree.checkToFrom_split_eq box5620_6_gram61_run box5620_6_gram61_left_eq box5620_6_gram61_right_eq box5620_6_gram62_checked box5620_6_gram63_checked

private def box5620_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram60_right.bind (run row5620Orientation.signs 5 0xa1735062a39760979073))).map Grid.toRows)
private def box5620_6_gram66_run0 : Option (Grid 12) := box5620_6_gram66_run0Rows.map Grid.ofRows
private theorem box5620_6_gram66_run0_eq : (box5620_6_gram60_right.bind (run row5620Orientation.signs 5 0xa1735062a39760979073)) = box5620_6_gram66_run0 := by decide +kernel

private theorem box5620_6_gram66_run : box5620_6_gram60_right.bind (run row5620Orientation.signs 5 0xa1735062a39760979073) = box5620_6_gram66_run0 :=
  box5620_6_gram66_run0_eq

private def box5620_6_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram66_run0 0 0 1 9 (41641930874279) false).map Grid.toRows)
private def box5620_6_gram66_left : Option (Grid 12) := box5620_6_gram66_leftRows.map Grid.ofRows
private theorem box5620_6_gram66_left_eq : splitChild? row5620Orientation.signs box5620_6_gram66_run0 0 0 1 9 (41641930874279) false = box5620_6_gram66_left := by decide +kernel

private def box5620_6_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram66_run0 0 0 1 9 (41641930874279) true).map Grid.toRows)
private def box5620_6_gram66_right : Option (Grid 12) := box5620_6_gram66_rightRows.map Grid.ofRows
private theorem box5620_6_gram66_right_eq : splitChild? row5620Orientation.signs box5620_6_gram66_run0 0 0 1 9 (41641930874279) true = box5620_6_gram66_right := by decide +kernel

private def box5620_6_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram66_left.bind (run row5620Orientation.signs 8 0x72a5a295a29175907290219095a2a29192612190))).map Grid.toRows)
private def box5620_6_gram67_run0 : Option (Grid 12) := box5620_6_gram67_run0Rows.map Grid.ofRows
private theorem box5620_6_gram67_run0_eq : (box5620_6_gram66_left.bind (run row5620Orientation.signs 8 0x72a5a295a29175907290219095a2a29192612190)) = box5620_6_gram67_run0 := by decide +kernel

private def box5620_6_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram67_run0.bind (run row5620Orientation.signs 2 0x72a5a295))).map Grid.toRows)
private def box5620_6_gram67_run8 : Option (Grid 12) := box5620_6_gram67_run8Rows.map Grid.ofRows
private theorem box5620_6_gram67_run8_eq : (box5620_6_gram67_run0.bind (run row5620Orientation.signs 2 0x72a5a295)) = box5620_6_gram67_run8 := by decide +kernel

private theorem box5620_6_gram67_run : box5620_6_gram66_left.bind (run row5620Orientation.signs 10 0x72a5a295a29175907290219095a2a29192612190) = box5620_6_gram67_run8 :=
  run_from_eq row5620Orientation.signs 8 2 0x72a5a295a29175907290219095a2a29192612190 box5620_6_gram67_run0_eq (box5620_6_gram67_run8_eq)

def box5620_6_gram67 : Tree 12 := .close 10 0x72a5a295a29175907290219095a2a29192612190
private theorem box5620_6_gram67_checked : box5620_6_gram67.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram66_left = true :=
  Tree.checkToFrom_close_eq box5620_6_gram67_run (by decide +kernel)

private def box5620_6_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram66_right.bind (run row5620Orientation.signs 2 0x82918194))).map Grid.toRows)
private def box5620_6_gram68_run0 : Option (Grid 12) := box5620_6_gram68_run0Rows.map Grid.ofRows
private theorem box5620_6_gram68_run0_eq : (box5620_6_gram66_right.bind (run row5620Orientation.signs 2 0x82918194)) = box5620_6_gram68_run0 := by decide +kernel

private theorem box5620_6_gram68_run : box5620_6_gram66_right.bind (run row5620Orientation.signs 2 0x82918194) = box5620_6_gram68_run0 :=
  box5620_6_gram68_run0_eq

private def box5620_6_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram68_run0 0 0 3 9 (-147400396177899) false).map Grid.toRows)
private def box5620_6_gram68_left : Option (Grid 12) := box5620_6_gram68_leftRows.map Grid.ofRows
private theorem box5620_6_gram68_left_eq : splitChild? row5620Orientation.signs box5620_6_gram68_run0 0 0 3 9 (-147400396177899) false = box5620_6_gram68_left := by decide +kernel

private def box5620_6_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram68_run0 0 0 3 9 (-147400396177899) true).map Grid.toRows)
private def box5620_6_gram68_right : Option (Grid 12) := box5620_6_gram68_rightRows.map Grid.ofRows
private theorem box5620_6_gram68_right_eq : splitChild? row5620Orientation.signs box5620_6_gram68_run0 0 0 3 9 (-147400396177899) true = box5620_6_gram68_right := by decide +kernel

private def box5620_6_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram68_left.bind (run row5620Orientation.signs 8 0x8342829142913261984192414321813021303210839632969286219442838062829142919841429081303210804380628291409180312190839681949073906398434391))).map Grid.toRows)
private def box5620_6_gram69_run0 : Option (Grid 12) := box5620_6_gram69_run0Rows.map Grid.ofRows
private theorem box5620_6_gram69_run0_eq : (box5620_6_gram68_left.bind (run row5620Orientation.signs 8 0x8342829142913261984192414321813021303210839632969286219442838062829142919841429081303210804380628291409180312190839681949073906398434391)) = box5620_6_gram69_run0 := by decide +kernel

private def box5620_6_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram69_run0.bind (run row5620Orientation.signs 8 0x83428291429132619841924143218130213032108396329692862194428380628291429198414290813032108043806282914091))).map Grid.toRows)
private def box5620_6_gram69_run8 : Option (Grid 12) := box5620_6_gram69_run8Rows.map Grid.ofRows
private theorem box5620_6_gram69_run8_eq : (box5620_6_gram69_run0.bind (run row5620Orientation.signs 8 0x83428291429132619841924143218130213032108396329692862194428380628291429198414290813032108043806282914091)) = box5620_6_gram69_run8 := by decide +kernel

private def box5620_6_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram69_run8.bind (run row5620Orientation.signs 8 0x834282914291326198419241432181302130321083963296928621944283806282914291))).map Grid.toRows)
private def box5620_6_gram69_run16 : Option (Grid 12) := box5620_6_gram69_run16Rows.map Grid.ofRows
private theorem box5620_6_gram69_run16_eq : (box5620_6_gram69_run8.bind (run row5620Orientation.signs 8 0x834282914291326198419241432181302130321083963296928621944283806282914291)) = box5620_6_gram69_run16 := by decide +kernel

private def box5620_6_gram69_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram69_run16.bind (run row5620Orientation.signs 8 0x8342829142913261984192414321813021303210))).map Grid.toRows)
private def box5620_6_gram69_run24 : Option (Grid 12) := box5620_6_gram69_run24Rows.map Grid.ofRows
private theorem box5620_6_gram69_run24_eq : (box5620_6_gram69_run16.bind (run row5620Orientation.signs 8 0x8342829142913261984192414321813021303210)) = box5620_6_gram69_run24 := by decide +kernel

private def box5620_6_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram69_run24.bind (run row5620Orientation.signs 2 0x83428291))).map Grid.toRows)
private def box5620_6_gram69_run32 : Option (Grid 12) := box5620_6_gram69_run32Rows.map Grid.ofRows
private theorem box5620_6_gram69_run32_eq : (box5620_6_gram69_run24.bind (run row5620Orientation.signs 2 0x83428291)) = box5620_6_gram69_run32 := by decide +kernel

private theorem box5620_6_gram69_run : box5620_6_gram68_left.bind (run row5620Orientation.signs 34 0x8342829142913261984192414321813021303210839632969286219442838062829142919841429081303210804380628291409180312190839681949073906398434391) = box5620_6_gram69_run32 :=
  run_from_eq row5620Orientation.signs 8 26 0x8342829142913261984192414321813021303210839632969286219442838062829142919841429081303210804380628291409180312190839681949073906398434391 box5620_6_gram69_run0_eq (run_from_eq row5620Orientation.signs 8 18 0x83428291429132619841924143218130213032108396329692862194428380628291429198414290813032108043806282914091 box5620_6_gram69_run8_eq (run_from_eq row5620Orientation.signs 8 10 0x834282914291326198419241432181302130321083963296928621944283806282914291 box5620_6_gram69_run16_eq (run_from_eq row5620Orientation.signs 8 2 0x8342829142913261984192414321813021303210 box5620_6_gram69_run24_eq (box5620_6_gram69_run32_eq))))

def box5620_6_gram69 : Tree 12 := .close 34 0x8342829142913261984192414321813021303210839632969286219442838062829142919841429081303210804380628291409180312190839681949073906398434391
private theorem box5620_6_gram69_checked : box5620_6_gram69.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram68_left = true :=
  Tree.checkToFrom_close_eq box5620_6_gram69_run (by decide +kernel)

private def box5620_6_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram68_right.bind (run row5620Orientation.signs 8 0x32102194928442834291438198419821813021308396329692868194806298328291984180314290321083968194816298328291409121903296819490639832))).map Grid.toRows)
private def box5620_6_gram70_run0 : Option (Grid 12) := box5620_6_gram70_run0Rows.map Grid.ofRows
private theorem box5620_6_gram70_run0_eq : (box5620_6_gram68_right.bind (run row5620Orientation.signs 8 0x32102194928442834291438198419821813021308396329692868194806298328291984180314290321083968194816298328291409121903296819490639832)) = box5620_6_gram70_run0 := by decide +kernel

private def box5620_6_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram70_run0.bind (run row5620Orientation.signs 8 0x321021949284428342914381984198218130213083963296928681948062983282919841803142903210839681948162))).map Grid.toRows)
private def box5620_6_gram70_run8 : Option (Grid 12) := box5620_6_gram70_run8Rows.map Grid.ofRows
private theorem box5620_6_gram70_run8_eq : (box5620_6_gram70_run0.bind (run row5620Orientation.signs 8 0x321021949284428342914381984198218130213083963296928681948062983282919841803142903210839681948162)) = box5620_6_gram70_run8 := by decide +kernel

private def box5620_6_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram70_run8.bind (run row5620Orientation.signs 8 0x3210219492844283429143819841982181302130839632969286819480629832))).map Grid.toRows)
private def box5620_6_gram70_run16 : Option (Grid 12) := box5620_6_gram70_run16Rows.map Grid.ofRows
private theorem box5620_6_gram70_run16_eq : (box5620_6_gram70_run8.bind (run row5620Orientation.signs 8 0x3210219492844283429143819841982181302130839632969286819480629832)) = box5620_6_gram70_run16 := by decide +kernel

private def box5620_6_gram70_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram70_run16.bind (run row5620Orientation.signs 8 0x32102194928442834291438198419821))).map Grid.toRows)
private def box5620_6_gram70_run24 : Option (Grid 12) := box5620_6_gram70_run24Rows.map Grid.ofRows
private theorem box5620_6_gram70_run24_eq : (box5620_6_gram70_run16.bind (run row5620Orientation.signs 8 0x32102194928442834291438198419821)) = box5620_6_gram70_run24 := by decide +kernel

private theorem box5620_6_gram70_run : box5620_6_gram68_right.bind (run row5620Orientation.signs 32 0x32102194928442834291438198419821813021308396329692868194806298328291984180314290321083968194816298328291409121903296819490639832) = box5620_6_gram70_run24 :=
  run_from_eq row5620Orientation.signs 8 24 0x32102194928442834291438198419821813021308396329692868194806298328291984180314290321083968194816298328291409121903296819490639832 box5620_6_gram70_run0_eq (run_from_eq row5620Orientation.signs 8 16 0x321021949284428342914381984198218130213083963296928681948062983282919841803142903210839681948162 box5620_6_gram70_run8_eq (run_from_eq row5620Orientation.signs 8 8 0x3210219492844283429143819841982181302130839632969286819480629832 box5620_6_gram70_run16_eq (box5620_6_gram70_run24_eq)))

def box5620_6_gram70 : Tree 12 := .close 32 0x32102194928442834291438198419821813021308396329692868194806298328291984180314290321083968194816298328291409121903296819490639832
private theorem box5620_6_gram70_checked : box5620_6_gram70.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram68_right = true :=
  Tree.checkToFrom_close_eq box5620_6_gram70_run (by decide +kernel)

def box5620_6_gram68 : Tree 12 := .split 2 0x82918194 3 9 (-147400396177899) box5620_6_gram69 box5620_6_gram70
private theorem box5620_6_gram68_checked : box5620_6_gram68.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram66_right = true :=
  Tree.checkToFrom_split_eq box5620_6_gram68_run box5620_6_gram68_left_eq box5620_6_gram68_right_eq box5620_6_gram69_checked box5620_6_gram70_checked

def box5620_6_gram66 : Tree 12 := .split 5 0xa1735062a39760979073 1 9 (41641930874279) box5620_6_gram67 box5620_6_gram68
private theorem box5620_6_gram66_checked : box5620_6_gram66.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram60_right = true :=
  Tree.checkToFrom_split_eq box5620_6_gram66_run box5620_6_gram66_left_eq box5620_6_gram66_right_eq box5620_6_gram67_checked box5620_6_gram68_checked

def box5620_6_gram60 : Tree 12 := .split 3 0x719676939063 7 9 (-89930292986378) box5620_6_gram61 box5620_6_gram66
private theorem box5620_6_gram60_checked : box5620_6_gram60.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram54_right = true :=
  Tree.checkToFrom_split_eq box5620_6_gram60_run box5620_6_gram60_left_eq box5620_6_gram60_right_eq box5620_6_gram61_checked box5620_6_gram66_checked

def box5620_6_gram54 : Tree 12 := .split 0 0x0 3 9 (-167058242280947) box5620_6_gram55 box5620_6_gram60
private theorem box5620_6_gram54_checked : box5620_6_gram54.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram53_left = true :=
  Tree.checkToFrom_split_eq box5620_6_gram54_run box5620_6_gram54_left_eq box5620_6_gram54_right_eq box5620_6_gram55_checked box5620_6_gram60_checked

private def box5620_6_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram53_right.bind (run row5620Orientation.signs 8 0x928198419821813021303210839621868194806282919841803198218130806282918031839681949321))).map Grid.toRows)
private def box5620_6_gram71_run0 : Option (Grid 12) := box5620_6_gram71_run0Rows.map Grid.ofRows
private theorem box5620_6_gram71_run0_eq : (box5620_6_gram53_right.bind (run row5620Orientation.signs 8 0x928198419821813021303210839621868194806282919841803198218130806282918031839681949321)) = box5620_6_gram71_run0 := by decide +kernel

private def box5620_6_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram71_run0.bind (run row5620Orientation.signs 8 0x9281984198218130213032108396218681948062829198418031))).map Grid.toRows)
private def box5620_6_gram71_run8 : Option (Grid 12) := box5620_6_gram71_run8Rows.map Grid.ofRows
private theorem box5620_6_gram71_run8_eq : (box5620_6_gram71_run0.bind (run row5620Orientation.signs 8 0x9281984198218130213032108396218681948062829198418031)) = box5620_6_gram71_run8 := by decide +kernel

private def box5620_6_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram71_run8.bind (run row5620Orientation.signs 5 0x92819841982181302130))).map Grid.toRows)
private def box5620_6_gram71_run16 : Option (Grid 12) := box5620_6_gram71_run16Rows.map Grid.ofRows
private theorem box5620_6_gram71_run16_eq : (box5620_6_gram71_run8.bind (run row5620Orientation.signs 5 0x92819841982181302130)) = box5620_6_gram71_run16 := by decide +kernel

private theorem box5620_6_gram71_run : box5620_6_gram53_right.bind (run row5620Orientation.signs 21 0x928198419821813021303210839621868194806282919841803198218130806282918031839681949321) = box5620_6_gram71_run16 :=
  run_from_eq row5620Orientation.signs 8 13 0x928198419821813021303210839621868194806282919841803198218130806282918031839681949321 box5620_6_gram71_run0_eq (run_from_eq row5620Orientation.signs 8 5 0x9281984198218130213032108396218681948062829198418031 box5620_6_gram71_run8_eq (box5620_6_gram71_run16_eq))

def box5620_6_gram71 : Tree 12 := .close 21 0x928198419821813021303210839621868194806282919841803198218130806282918031839681949321
private theorem box5620_6_gram71_checked : box5620_6_gram71.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram53_right = true :=
  Tree.checkToFrom_close_eq box5620_6_gram71_run (by decide +kernel)

def box5620_6_gram53 : Tree 12 := .split 0 0x0 1 9 (63219753662580) box5620_6_gram54 box5620_6_gram71
private theorem box5620_6_gram53_checked : box5620_6_gram53.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram52_left = true :=
  Tree.checkToFrom_split_eq box5620_6_gram53_run box5620_6_gram53_left_eq box5620_6_gram53_right_eq box5620_6_gram54_checked box5620_6_gram71_checked

private def box5620_6_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram52_right.bind (run row5620Orientation.signs 7 0x937676939063a397937676939073))).map Grid.toRows)
private def box5620_6_gram72_run0 : Option (Grid 12) := box5620_6_gram72_run0Rows.map Grid.ofRows
private theorem box5620_6_gram72_run0_eq : (box5620_6_gram52_right.bind (run row5620Orientation.signs 7 0x937676939063a397937676939073)) = box5620_6_gram72_run0 := by decide +kernel

private theorem box5620_6_gram72_run : box5620_6_gram52_right.bind (run row5620Orientation.signs 7 0x937676939063a397937676939073) = box5620_6_gram72_run0 :=
  box5620_6_gram72_run0_eq

private def box5620_6_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram72_run0 0 0 1 9 (63219753662580) false).map Grid.toRows)
private def box5620_6_gram72_left : Option (Grid 12) := box5620_6_gram72_leftRows.map Grid.ofRows
private theorem box5620_6_gram72_left_eq : splitChild? row5620Orientation.signs box5620_6_gram72_run0 0 0 1 9 (63219753662580) false = box5620_6_gram72_left := by decide +kernel

private def box5620_6_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram72_run0 0 0 1 9 (63219753662580) true).map Grid.toRows)
private def box5620_6_gram72_right : Option (Grid 12) := box5620_6_gram72_rightRows.map Grid.ofRows
private theorem box5620_6_gram72_right_eq : splitChild? row5620Orientation.signs box5620_6_gram72_run0 0 0 1 9 (63219753662580) true = box5620_6_gram72_right := by decide +kernel

private def box5620_6_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram72_left.bind (run row5620Orientation.signs 3 0xa091a1737192))).map Grid.toRows)
private def box5620_6_gram73_run0 : Option (Grid 12) := box5620_6_gram73_run0Rows.map Grid.ofRows
private theorem box5620_6_gram73_run0_eq : (box5620_6_gram72_left.bind (run row5620Orientation.signs 3 0xa091a1737192)) = box5620_6_gram73_run0 := by decide +kernel

private theorem box5620_6_gram73_run : box5620_6_gram72_left.bind (run row5620Orientation.signs 3 0xa091a1737192) = box5620_6_gram73_run0 :=
  box5620_6_gram73_run0_eq

private def box5620_6_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram73_run0 0 0 3 9 (-159104090424832) false).map Grid.toRows)
private def box5620_6_gram73_left : Option (Grid 12) := box5620_6_gram73_leftRows.map Grid.ofRows
private theorem box5620_6_gram73_left_eq : splitChild? row5620Orientation.signs box5620_6_gram73_run0 0 0 3 9 (-159104090424832) false = box5620_6_gram73_left := by decide +kernel

private def box5620_6_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram73_run0 0 0 3 9 (-159104090424832) true).map Grid.toRows)
private def box5620_6_gram73_right : Option (Grid 12) := box5620_6_gram73_rightRows.map Grid.ofRows
private theorem box5620_6_gram73_right_eq : splitChild? row5620Orientation.signs box5620_6_gram73_run0 0 0 3 9 (-159104090424832) true = box5620_6_gram73_right := by decide +kernel

private def box5620_6_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram73_left.bind (run row5620Orientation.signs 8 0xa590957075606520a09750977096907650927691926195a091306130a09760977096917690767693609390739763))).map Grid.toRows)
private def box5620_6_gram74_run0 : Option (Grid 12) := box5620_6_gram74_run0Rows.map Grid.ofRows
private theorem box5620_6_gram74_run0_eq : (box5620_6_gram73_left.bind (run row5620Orientation.signs 8 0xa590957075606520a09750977096907650927691926195a091306130a09760977096917690767693609390739763)) = box5620_6_gram74_run0 := by decide +kernel

private def box5620_6_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram74_run0.bind (run row5620Orientation.signs 8 0xa590957075606520a09750977096907650927691926195a091306130a097))).map Grid.toRows)
private def box5620_6_gram74_run8 : Option (Grid 12) := box5620_6_gram74_run8Rows.map Grid.ofRows
private theorem box5620_6_gram74_run8_eq : (box5620_6_gram74_run0.bind (run row5620Orientation.signs 8 0xa590957075606520a09750977096907650927691926195a091306130a097)) = box5620_6_gram74_run8 := by decide +kernel

private def box5620_6_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram74_run8.bind (run row5620Orientation.signs 7 0xa590957075606520a09750977096))).map Grid.toRows)
private def box5620_6_gram74_run16 : Option (Grid 12) := box5620_6_gram74_run16Rows.map Grid.ofRows
private theorem box5620_6_gram74_run16_eq : (box5620_6_gram74_run8.bind (run row5620Orientation.signs 7 0xa590957075606520a09750977096)) = box5620_6_gram74_run16 := by decide +kernel

private theorem box5620_6_gram74_run : box5620_6_gram73_left.bind (run row5620Orientation.signs 23 0xa590957075606520a09750977096907650927691926195a091306130a09760977096917690767693609390739763) = box5620_6_gram74_run16 :=
  run_from_eq row5620Orientation.signs 8 15 0xa590957075606520a09750977096907650927691926195a091306130a09760977096917690767693609390739763 box5620_6_gram74_run0_eq (run_from_eq row5620Orientation.signs 8 7 0xa590957075606520a09750977096907650927691926195a091306130a097 box5620_6_gram74_run8_eq (box5620_6_gram74_run16_eq))

def box5620_6_gram74 : Tree 12 := .close 23 0xa590957075606520a09750977096907650927691926195a091306130a09760977096917690767693609390739763
private theorem box5620_6_gram74_checked : box5620_6_gram74.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram73_left = true :=
  Tree.checkToFrom_close_eq box5620_6_gram74_run (by decide +kernel)

private def box5620_6_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram73_right.bind (run row5620Orientation.signs 8 0x7031729021907196a0769076a1735062983240919261326170312190321065a7a697a39761976097719691769076a06397612190a697a6917691619760977196a69376939063))).map Grid.toRows)
private def box5620_6_gram75_run0 : Option (Grid 12) := box5620_6_gram75_run0Rows.map Grid.ofRows
private theorem box5620_6_gram75_run0_eq : (box5620_6_gram73_right.bind (run row5620Orientation.signs 8 0x7031729021907196a0769076a1735062983240919261326170312190321065a7a697a39761976097719691769076a06397612190a697a6917691619760977196a69376939063)) = box5620_6_gram75_run0 := by decide +kernel

private def box5620_6_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram75_run0.bind (run row5620Orientation.signs 8 0x7031729021907196a0769076a1735062983240919261326170312190321065a7a697a39761976097719691769076a06397612190a697))).map Grid.toRows)
private def box5620_6_gram75_run8 : Option (Grid 12) := box5620_6_gram75_run8Rows.map Grid.ofRows
private theorem box5620_6_gram75_run8_eq : (box5620_6_gram75_run0.bind (run row5620Orientation.signs 8 0x7031729021907196a0769076a1735062983240919261326170312190321065a7a697a39761976097719691769076a06397612190a697)) = box5620_6_gram75_run8 := by decide +kernel

private def box5620_6_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram75_run8.bind (run row5620Orientation.signs 8 0x7031729021907196a0769076a1735062983240919261326170312190321065a7a697a3976197))).map Grid.toRows)
private def box5620_6_gram75_run16 : Option (Grid 12) := box5620_6_gram75_run16Rows.map Grid.ofRows
private theorem box5620_6_gram75_run16_eq : (box5620_6_gram75_run8.bind (run row5620Orientation.signs 8 0x7031729021907196a0769076a1735062983240919261326170312190321065a7a697a3976197)) = box5620_6_gram75_run16 := by decide +kernel

private def box5620_6_gram75_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram75_run16.bind (run row5620Orientation.signs 8 0x7031729021907196a0769076a1735062983240919261))).map Grid.toRows)
private def box5620_6_gram75_run24 : Option (Grid 12) := box5620_6_gram75_run24Rows.map Grid.ofRows
private theorem box5620_6_gram75_run24_eq : (box5620_6_gram75_run16.bind (run row5620Orientation.signs 8 0x7031729021907196a0769076a1735062983240919261)) = box5620_6_gram75_run24 := by decide +kernel

private def box5620_6_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram75_run24.bind (run row5620Orientation.signs 3 0x703172902190))).map Grid.toRows)
private def box5620_6_gram75_run32 : Option (Grid 12) := box5620_6_gram75_run32Rows.map Grid.ofRows
private theorem box5620_6_gram75_run32_eq : (box5620_6_gram75_run24.bind (run row5620Orientation.signs 3 0x703172902190)) = box5620_6_gram75_run32 := by decide +kernel

private theorem box5620_6_gram75_run : box5620_6_gram73_right.bind (run row5620Orientation.signs 35 0x7031729021907196a0769076a1735062983240919261326170312190321065a7a697a39761976097719691769076a06397612190a697a6917691619760977196a69376939063) = box5620_6_gram75_run32 :=
  run_from_eq row5620Orientation.signs 8 27 0x7031729021907196a0769076a1735062983240919261326170312190321065a7a697a39761976097719691769076a06397612190a697a6917691619760977196a69376939063 box5620_6_gram75_run0_eq (run_from_eq row5620Orientation.signs 8 19 0x7031729021907196a0769076a1735062983240919261326170312190321065a7a697a39761976097719691769076a06397612190a697 box5620_6_gram75_run8_eq (run_from_eq row5620Orientation.signs 8 11 0x7031729021907196a0769076a1735062983240919261326170312190321065a7a697a3976197 box5620_6_gram75_run16_eq (run_from_eq row5620Orientation.signs 8 3 0x7031729021907196a0769076a1735062983240919261 box5620_6_gram75_run24_eq (box5620_6_gram75_run32_eq))))

private def box5620_6_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram75_run32 0 0 7 9 (-47951879423899) false).map Grid.toRows)
private def box5620_6_gram75_left : Option (Grid 12) := box5620_6_gram75_leftRows.map Grid.ofRows
private theorem box5620_6_gram75_left_eq : splitChild? row5620Orientation.signs box5620_6_gram75_run32 0 0 7 9 (-47951879423899) false = box5620_6_gram75_left := by decide +kernel

private def box5620_6_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram75_run32 0 0 7 9 (-47951879423899) true).map Grid.toRows)
private def box5620_6_gram75_right : Option (Grid 12) := box5620_6_gram75_rightRows.map Grid.ofRows
private theorem box5620_6_gram75_right_eq : splitChild? row5620Orientation.signs box5620_6_gram75_run32 0 0 7 9 (-47951879423899) true = box5620_6_gram75_right := by decide +kernel

private def box5620_6_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram75_left.bind (run row5620Orientation.signs 8 0x31203297219772a57590a29772a5a29595a2a297907672a5a2955062a261926195a065a7a6976197a09760977196))).map Grid.toRows)
private def box5620_6_gram76_run0 : Option (Grid 12) := box5620_6_gram76_run0Rows.map Grid.ofRows
private theorem box5620_6_gram76_run0_eq : (box5620_6_gram75_left.bind (run row5620Orientation.signs 8 0x31203297219772a57590a29772a5a29595a2a297907672a5a2955062a261926195a065a7a6976197a09760977196)) = box5620_6_gram76_run0 := by decide +kernel

private def box5620_6_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram76_run0.bind (run row5620Orientation.signs 8 0x31203297219772a57590a29772a5a29595a2a297907672a5a2955062a261))).map Grid.toRows)
private def box5620_6_gram76_run8 : Option (Grid 12) := box5620_6_gram76_run8Rows.map Grid.ofRows
private theorem box5620_6_gram76_run8_eq : (box5620_6_gram76_run0.bind (run row5620Orientation.signs 8 0x31203297219772a57590a29772a5a29595a2a297907672a5a2955062a261)) = box5620_6_gram76_run8 := by decide +kernel

private def box5620_6_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram76_run8.bind (run row5620Orientation.signs 7 0x31203297219772a57590a29772a5))).map Grid.toRows)
private def box5620_6_gram76_run16 : Option (Grid 12) := box5620_6_gram76_run16Rows.map Grid.ofRows
private theorem box5620_6_gram76_run16_eq : (box5620_6_gram76_run8.bind (run row5620Orientation.signs 7 0x31203297219772a57590a29772a5)) = box5620_6_gram76_run16 := by decide +kernel

private theorem box5620_6_gram76_run : box5620_6_gram75_left.bind (run row5620Orientation.signs 23 0x31203297219772a57590a29772a5a29595a2a297907672a5a2955062a261926195a065a7a6976197a09760977196) = box5620_6_gram76_run16 :=
  run_from_eq row5620Orientation.signs 8 15 0x31203297219772a57590a29772a5a29595a2a297907672a5a2955062a261926195a065a7a6976197a09760977196 box5620_6_gram76_run0_eq (run_from_eq row5620Orientation.signs 8 7 0x31203297219772a57590a29772a5a29595a2a297907672a5a2955062a261 box5620_6_gram76_run8_eq (box5620_6_gram76_run16_eq))

def box5620_6_gram76 : Tree 12 := .close 23 0x31203297219772a57590a29772a5a29595a2a297907672a5a2955062a261926195a065a7a6976197a09760977196
private theorem box5620_6_gram76_checked : box5620_6_gram76.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram75_left = true :=
  Tree.checkToFrom_close_eq box5620_6_gram76_run (by decide +kernel)

private def box5620_6_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram75_right.bind (run row5620Orientation.signs 8 0x4283826343914291926132614290219083b761978796719692769176907690736073716376917290))).map Grid.toRows)
private def box5620_6_gram77_run0 : Option (Grid 12) := box5620_6_gram77_run0Rows.map Grid.ofRows
private theorem box5620_6_gram77_run0_eq : (box5620_6_gram75_right.bind (run row5620Orientation.signs 8 0x4283826343914291926132614290219083b761978796719692769176907690736073716376917290)) = box5620_6_gram77_run0 := by decide +kernel

private def box5620_6_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram77_run0.bind (run row5620Orientation.signs 8 0x4283826343914291926132614290219083b7619787967196))).map Grid.toRows)
private def box5620_6_gram77_run8 : Option (Grid 12) := box5620_6_gram77_run8Rows.map Grid.ofRows
private theorem box5620_6_gram77_run8_eq : (box5620_6_gram77_run0.bind (run row5620Orientation.signs 8 0x4283826343914291926132614290219083b7619787967196)) = box5620_6_gram77_run8 := by decide +kernel

private def box5620_6_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram77_run8.bind (run row5620Orientation.signs 4 0x4283826343914291))).map Grid.toRows)
private def box5620_6_gram77_run16 : Option (Grid 12) := box5620_6_gram77_run16Rows.map Grid.ofRows
private theorem box5620_6_gram77_run16_eq : (box5620_6_gram77_run8.bind (run row5620Orientation.signs 4 0x4283826343914291)) = box5620_6_gram77_run16 := by decide +kernel

private theorem box5620_6_gram77_run : box5620_6_gram75_right.bind (run row5620Orientation.signs 20 0x4283826343914291926132614290219083b761978796719692769176907690736073716376917290) = box5620_6_gram77_run16 :=
  run_from_eq row5620Orientation.signs 8 12 0x4283826343914291926132614290219083b761978796719692769176907690736073716376917290 box5620_6_gram77_run0_eq (run_from_eq row5620Orientation.signs 8 4 0x4283826343914291926132614290219083b7619787967196 box5620_6_gram77_run8_eq (box5620_6_gram77_run16_eq))

def box5620_6_gram77 : Tree 12 := .close 20 0x4283826343914291926132614290219083b761978796719692769176907690736073716376917290
private theorem box5620_6_gram77_checked : box5620_6_gram77.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram75_right = true :=
  Tree.checkToFrom_close_eq box5620_6_gram77_run (by decide +kernel)

def box5620_6_gram75 : Tree 12 := .split 35 0x7031729021907196a0769076a1735062983240919261326170312190321065a7a697a39761976097719691769076a06397612190a697a6917691619760977196a69376939063 7 9 (-47951879423899) box5620_6_gram76 box5620_6_gram77
private theorem box5620_6_gram75_checked : box5620_6_gram75.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram73_right = true :=
  Tree.checkToFrom_split_eq box5620_6_gram75_run box5620_6_gram75_left_eq box5620_6_gram75_right_eq box5620_6_gram76_checked box5620_6_gram77_checked

def box5620_6_gram73 : Tree 12 := .split 3 0xa091a1737192 3 9 (-159104090424832) box5620_6_gram74 box5620_6_gram75
private theorem box5620_6_gram73_checked : box5620_6_gram73.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram72_left = true :=
  Tree.checkToFrom_split_eq box5620_6_gram73_run box5620_6_gram73_left_eq box5620_6_gram73_right_eq box5620_6_gram74_checked box5620_6_gram75_checked

private def box5620_6_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram72_right.bind (run row5620Orientation.signs 8 0x928198419821813021303210839621868194806282919841803198218130806282918031839681949321))).map Grid.toRows)
private def box5620_6_gram78_run0 : Option (Grid 12) := box5620_6_gram78_run0Rows.map Grid.ofRows
private theorem box5620_6_gram78_run0_eq : (box5620_6_gram72_right.bind (run row5620Orientation.signs 8 0x928198419821813021303210839621868194806282919841803198218130806282918031839681949321)) = box5620_6_gram78_run0 := by decide +kernel

private def box5620_6_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram78_run0.bind (run row5620Orientation.signs 8 0x9281984198218130213032108396218681948062829198418031))).map Grid.toRows)
private def box5620_6_gram78_run8 : Option (Grid 12) := box5620_6_gram78_run8Rows.map Grid.ofRows
private theorem box5620_6_gram78_run8_eq : (box5620_6_gram78_run0.bind (run row5620Orientation.signs 8 0x9281984198218130213032108396218681948062829198418031)) = box5620_6_gram78_run8 := by decide +kernel

private def box5620_6_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram78_run8.bind (run row5620Orientation.signs 5 0x92819841982181302130))).map Grid.toRows)
private def box5620_6_gram78_run16 : Option (Grid 12) := box5620_6_gram78_run16Rows.map Grid.ofRows
private theorem box5620_6_gram78_run16_eq : (box5620_6_gram78_run8.bind (run row5620Orientation.signs 5 0x92819841982181302130)) = box5620_6_gram78_run16 := by decide +kernel

private theorem box5620_6_gram78_run : box5620_6_gram72_right.bind (run row5620Orientation.signs 21 0x928198419821813021303210839621868194806282919841803198218130806282918031839681949321) = box5620_6_gram78_run16 :=
  run_from_eq row5620Orientation.signs 8 13 0x928198419821813021303210839621868194806282919841803198218130806282918031839681949321 box5620_6_gram78_run0_eq (run_from_eq row5620Orientation.signs 8 5 0x9281984198218130213032108396218681948062829198418031 box5620_6_gram78_run8_eq (box5620_6_gram78_run16_eq))

def box5620_6_gram78 : Tree 12 := .close 21 0x928198419821813021303210839621868194806282919841803198218130806282918031839681949321
private theorem box5620_6_gram78_checked : box5620_6_gram78.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram72_right = true :=
  Tree.checkToFrom_close_eq box5620_6_gram78_run (by decide +kernel)

def box5620_6_gram72 : Tree 12 := .split 7 0x937676939063a397937676939073 1 9 (63219753662580) box5620_6_gram73 box5620_6_gram78
private theorem box5620_6_gram72_checked : box5620_6_gram72.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram52_right = true :=
  Tree.checkToFrom_split_eq box5620_6_gram72_run box5620_6_gram72_left_eq box5620_6_gram72_right_eq box5620_6_gram73_checked box5620_6_gram78_checked

def box5620_6_gram52 : Tree 12 := .split 3 0x726390739843 7 9 (-66641564686245) box5620_6_gram53 box5620_6_gram72
private theorem box5620_6_gram52_checked : box5620_6_gram52.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram51_left = true :=
  Tree.checkToFrom_split_eq box5620_6_gram52_run box5620_6_gram52_left_eq box5620_6_gram52_right_eq box5620_6_gram53_checked box5620_6_gram72_checked

private def box5620_6_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram51_right.bind (run row5620Orientation.signs 8 0x21868194983291328291329198419231932121303210819491848162983291329321213032108194918482938162983291329321213032968293))).map Grid.toRows)
private def box5620_6_gram79_run0 : Option (Grid 12) := box5620_6_gram79_run0Rows.map Grid.ofRows
private theorem box5620_6_gram79_run0_eq : (box5620_6_gram51_right.bind (run row5620Orientation.signs 8 0x21868194983291328291329198419231932121303210819491848162983291329321213032108194918482938162983291329321213032968293)) = box5620_6_gram79_run0 := by decide +kernel

private def box5620_6_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram79_run0.bind (run row5620Orientation.signs 8 0x218681949832913282913291984192319321213032108194918481629832913293212130321081949184))).map Grid.toRows)
private def box5620_6_gram79_run8 : Option (Grid 12) := box5620_6_gram79_run8Rows.map Grid.ofRows
private theorem box5620_6_gram79_run8_eq : (box5620_6_gram79_run0.bind (run row5620Orientation.signs 8 0x218681949832913282913291984192319321213032108194918481629832913293212130321081949184)) = box5620_6_gram79_run8 := by decide +kernel

private def box5620_6_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram79_run8.bind (run row5620Orientation.signs 8 0x2186819498329132829132919841923193212130321081949184))).map Grid.toRows)
private def box5620_6_gram79_run16 : Option (Grid 12) := box5620_6_gram79_run16Rows.map Grid.ofRows
private theorem box5620_6_gram79_run16_eq : (box5620_6_gram79_run8.bind (run row5620Orientation.signs 8 0x2186819498329132829132919841923193212130321081949184)) = box5620_6_gram79_run16 := by decide +kernel

private def box5620_6_gram79_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram79_run16.bind (run row5620Orientation.signs 5 0x21868194983291328291))).map Grid.toRows)
private def box5620_6_gram79_run24 : Option (Grid 12) := box5620_6_gram79_run24Rows.map Grid.ofRows
private theorem box5620_6_gram79_run24_eq : (box5620_6_gram79_run16.bind (run row5620Orientation.signs 5 0x21868194983291328291)) = box5620_6_gram79_run24 := by decide +kernel

private theorem box5620_6_gram79_run : box5620_6_gram51_right.bind (run row5620Orientation.signs 29 0x21868194983291328291329198419231932121303210819491848162983291329321213032108194918482938162983291329321213032968293) = box5620_6_gram79_run24 :=
  run_from_eq row5620Orientation.signs 8 21 0x21868194983291328291329198419231932121303210819491848162983291329321213032108194918482938162983291329321213032968293 box5620_6_gram79_run0_eq (run_from_eq row5620Orientation.signs 8 13 0x218681949832913282913291984192319321213032108194918481629832913293212130321081949184 box5620_6_gram79_run8_eq (run_from_eq row5620Orientation.signs 8 5 0x2186819498329132829132919841923193212130321081949184 box5620_6_gram79_run16_eq (box5620_6_gram79_run24_eq)))

def box5620_6_gram79 : Tree 12 := .close 29 0x21868194983291328291329198419231932121303210819491848162983291329321213032108194918482938162983291329321213032968293
private theorem box5620_6_gram79_checked : box5620_6_gram79.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram51_right = true :=
  Tree.checkToFrom_close_eq box5620_6_gram79_run (by decide +kernel)

def box5620_6_gram51 : Tree 12 := .split 0 0x0 3 9 (-127742550074850) box5620_6_gram52 box5620_6_gram79
private theorem box5620_6_gram51_checked : box5620_6_gram51.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram50_left = true :=
  Tree.checkToFrom_split_eq box5620_6_gram51_run box5620_6_gram51_left_eq box5620_6_gram51_right_eq box5620_6_gram52_checked box5620_6_gram79_checked

private def box5620_6_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram50_right.bind (run row5620Orientation.signs 5 0x21868194829398329321))).map Grid.toRows)
private def box5620_6_gram80_run0 : Option (Grid 12) := box5620_6_gram80_run0Rows.map Grid.ofRows
private theorem box5620_6_gram80_run0_eq : (box5620_6_gram50_right.bind (run row5620Orientation.signs 5 0x21868194829398329321)) = box5620_6_gram80_run0 := by decide +kernel

private theorem box5620_6_gram80_run : box5620_6_gram50_right.bind (run row5620Orientation.signs 5 0x21868194829398329321) = box5620_6_gram80_run0 :=
  box5620_6_gram80_run0_eq

def box5620_6_gram80 : Tree 12 := .close 5 0x21868194829398329321
private theorem box5620_6_gram80_checked : box5620_6_gram80.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram50_right = true :=
  Tree.checkToFrom_close_eq box5620_6_gram80_run (by decide +kernel)

def box5620_6_gram50 : Tree 12 := .split 19 0x2130321082639362506260323261213032103261213032103261213032109162326121303210 1 9 (106375399239183) box5620_6_gram51 box5620_6_gram80
theorem box5620_6_gram50_checked : box5620_6_gram50.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box5620_6_gram50_run box5620_6_gram50_left_eq box5620_6_gram50_right_eq box5620_6_gram51_checked box5620_6_gram80_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
