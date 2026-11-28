module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box06.Bounds

/-! # Gram checks for row 30493 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram31_right.bind (run row30493Orientation.signs 1 0x8720))).map Grid.toRows)
private def box30493_6_gram53_run0 : Option (Grid 12) := box30493_6_gram53_run0Rows.map Grid.ofRows
private theorem box30493_6_gram53_run0_eq : (box30493_6_gram31_right.bind (run row30493Orientation.signs 1 0x8720)) = box30493_6_gram53_run0 := by decide +kernel

private theorem box30493_6_gram53_run : box30493_6_gram31_right.bind (run row30493Orientation.signs 1 0x8720) = box30493_6_gram53_run0 :=
  box30493_6_gram53_run0_eq

private def box30493_6_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram53_run0 0 0 2 3 (78285928836310) false).map Grid.toRows)
private def box30493_6_gram53_left : Option (Grid 12) := box30493_6_gram53_leftRows.map Grid.ofRows
private theorem box30493_6_gram53_left_eq : splitChild? row30493Orientation.signs box30493_6_gram53_run0 0 0 2 3 (78285928836310) false = box30493_6_gram53_left := by decide +kernel

private def box30493_6_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram53_run0 0 0 2 3 (78285928836310) true).map Grid.toRows)
private def box30493_6_gram53_right : Option (Grid 12) := box30493_6_gram53_rightRows.map Grid.ofRows
private theorem box30493_6_gram53_right_eq : splitChild? row30493Orientation.signs box30493_6_gram53_run0 0 0 2 3 (78285928836310) true = box30493_6_gram53_right := by decide +kernel

private def box30493_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram53_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_6_gram54_run0 : Option (Grid 12) := box30493_6_gram54_run0Rows.map Grid.ofRows
private theorem box30493_6_gram54_run0_eq : (box30493_6_gram53_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_6_gram54_run0 := by decide +kernel

private theorem box30493_6_gram54_run : box30493_6_gram53_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_6_gram54_run0 :=
  box30493_6_gram54_run0_eq

private def box30493_6_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram54_run0 0 0 3 5 (-78285928836312) false).map Grid.toRows)
private def box30493_6_gram54_left : Option (Grid 12) := box30493_6_gram54_leftRows.map Grid.ofRows
private theorem box30493_6_gram54_left_eq : splitChild? row30493Orientation.signs box30493_6_gram54_run0 0 0 3 5 (-78285928836312) false = box30493_6_gram54_left := by decide +kernel

private def box30493_6_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram54_run0 0 0 3 5 (-78285928836312) true).map Grid.toRows)
private def box30493_6_gram54_right : Option (Grid 12) := box30493_6_gram54_rightRows.map Grid.ofRows
private theorem box30493_6_gram54_right_eq : splitChild? row30493Orientation.signs box30493_6_gram54_run0 0 0 3 5 (-78285928836312) true = box30493_6_gram54_right := by decide +kernel

private def box30493_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram54_left.bind (run row30493Orientation.signs 18 0xa2b7a7b3a3b8b8539853b253b8602150b375b07580739563875386536352605275325032))).map Grid.toRows)
private def box30493_6_gram55_run0 : Option (Grid 12) := box30493_6_gram55_run0Rows.map Grid.ofRows
private theorem box30493_6_gram55_run0_eq : (box30493_6_gram54_left.bind (run row30493Orientation.signs 18 0xa2b7a7b3a3b8b8539853b253b8602150b375b07580739563875386536352605275325032)) = box30493_6_gram55_run0 := by decide +kernel

private theorem box30493_6_gram55_run : box30493_6_gram54_left.bind (run row30493Orientation.signs 18 0xa2b7a7b3a3b8b8539853b253b8602150b375b07580739563875386536352605275325032) = box30493_6_gram55_run0 :=
  box30493_6_gram55_run0_eq

private def box30493_6_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram55_run0 0 0 2 3 (72463746761277) false).map Grid.toRows)
private def box30493_6_gram55_left : Option (Grid 12) := box30493_6_gram55_leftRows.map Grid.ofRows
private theorem box30493_6_gram55_left_eq : splitChild? row30493Orientation.signs box30493_6_gram55_run0 0 0 2 3 (72463746761277) false = box30493_6_gram55_left := by decide +kernel

private def box30493_6_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram55_run0 0 0 2 3 (72463746761277) true).map Grid.toRows)
private def box30493_6_gram55_right : Option (Grid 12) := box30493_6_gram55_rightRows.map Grid.ofRows
private theorem box30493_6_gram55_right_eq : splitChild? row30493Orientation.signs box30493_6_gram55_run0 0 0 2 3 (72463746761277) true = box30493_6_gram55_right := by decide +kernel

private def box30493_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram55_left.bind (run row30493Orientation.signs 30 0x3196617591a4a194a1b3a982a3827120312092b6b1759175a2b3b9539853a3827632b16071602150a2b376839563b263b06382536352605275325032))).map Grid.toRows)
private def box30493_6_gram56_run0 : Option (Grid 12) := box30493_6_gram56_run0Rows.map Grid.ofRows
private theorem box30493_6_gram56_run0_eq : (box30493_6_gram55_left.bind (run row30493Orientation.signs 30 0x3196617591a4a194a1b3a982a3827120312092b6b1759175a2b3b9539853a3827632b16071602150a2b376839563b263b06382536352605275325032)) = box30493_6_gram56_run0 := by decide +kernel

private theorem box30493_6_gram56_run : box30493_6_gram55_left.bind (run row30493Orientation.signs 30 0x3196617591a4a194a1b3a982a3827120312092b6b1759175a2b3b9539853a3827632b16071602150a2b376839563b263b06382536352605275325032) = box30493_6_gram56_run0 :=
  box30493_6_gram56_run0_eq

def box30493_6_gram56 : Tree 12 := .close 30 0x3196617591a4a194a1b3a982a3827120312092b6b1759175a2b3b9539853a3827632b16071602150a2b376839563b263b06382536352605275325032
private theorem box30493_6_gram56_checked : box30493_6_gram56.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram55_left = true :=
  Tree.checkToFrom_close_eq box30493_6_gram56_run (by decide +kernel)

private def box30493_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram55_right.bind (run row30493Orientation.signs 32 0x319691a4a194a1b3b1a3a982a382a185b1756175b194a194a5b3a2b3a982a38281607120312092b691756175a2b38073b9539853975387327632716021507120a3b8b896b975b37597839563b26387538653765382536352605298329532753270325032))).map Grid.toRows)
private def box30493_6_gram57_run0 : Option (Grid 12) := box30493_6_gram57_run0Rows.map Grid.ofRows
private theorem box30493_6_gram57_run0_eq : (box30493_6_gram55_right.bind (run row30493Orientation.signs 32 0x319691a4a194a1b3b1a3a982a382a185b1756175b194a194a5b3a2b3a982a38281607120312092b691756175a2b38073b9539853975387327632716021507120a3b8b896b975b37597839563b26387538653765382536352605298329532753270325032)) = box30493_6_gram57_run0 := by decide +kernel

private def box30493_6_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram57_run0.bind (run row30493Orientation.signs 18 0x319691a4a194a1b3b1a3a982a382a185b1756175b194a194a5b3a2b3a982a38281607120))).map Grid.toRows)
private def box30493_6_gram57_run32 : Option (Grid 12) := box30493_6_gram57_run32Rows.map Grid.ofRows
private theorem box30493_6_gram57_run32_eq : (box30493_6_gram57_run0.bind (run row30493Orientation.signs 18 0x319691a4a194a1b3b1a3a982a382a185b1756175b194a194a5b3a2b3a982a38281607120)) = box30493_6_gram57_run32 := by decide +kernel

private theorem box30493_6_gram57_run : box30493_6_gram55_right.bind (run row30493Orientation.signs 50 0x319691a4a194a1b3b1a3a982a382a185b1756175b194a194a5b3a2b3a982a38281607120312092b691756175a2b38073b9539853975387327632716021507120a3b8b896b975b37597839563b26387538653765382536352605298329532753270325032) = box30493_6_gram57_run32 :=
  run_from_eq row30493Orientation.signs 32 18 0x319691a4a194a1b3b1a3a982a382a185b1756175b194a194a5b3a2b3a982a38281607120312092b691756175a2b38073b9539853975387327632716021507120a3b8b896b975b37597839563b26387538653765382536352605298329532753270325032 box30493_6_gram57_run0_eq (box30493_6_gram57_run32_eq)

def box30493_6_gram57 : Tree 12 := .close 50 0x319691a4a194a1b3b1a3a982a382a185b1756175b194a194a5b3a2b3a982a38281607120312092b691756175a2b38073b9539853975387327632716021507120a3b8b896b975b37597839563b26387538653765382536352605298329532753270325032
private theorem box30493_6_gram57_checked : box30493_6_gram57.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram55_right = true :=
  Tree.checkToFrom_close_eq box30493_6_gram57_run (by decide +kernel)

def box30493_6_gram55 : Tree 12 := .split 18 0xa2b7a7b3a3b8b8539853b253b8602150b375b07580739563875386536352605275325032 2 3 (72463746761277) box30493_6_gram56 box30493_6_gram57
private theorem box30493_6_gram55_checked : box30493_6_gram55.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram54_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram55_run box30493_6_gram55_left_eq box30493_6_gram55_right_eq box30493_6_gram56_checked box30493_6_gram57_checked

private def box30493_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram54_right.bind (run row30493Orientation.signs 32 0x913031ba91a4a194a982a3829032a280a1859175a5b3a2b3a0b3a0839853a3829532a061a051a68092b6a194a2b3a083b953a982a3829532a2b3a382983292b6a1859175a5b3a2b3b9539753a382953292b6a2b3b953a3829532816092b6b1756175a2b3b953b07295327120a3b8a2b792b6b896a7b3b953b853b253983271602160215076b5b375768380739563b0638753865382536352605275325032))).map Grid.toRows)
private def box30493_6_gram58_run0 : Option (Grid 12) := box30493_6_gram58_run0Rows.map Grid.ofRows
private theorem box30493_6_gram58_run0_eq : (box30493_6_gram54_right.bind (run row30493Orientation.signs 32 0x913031ba91a4a194a982a3829032a280a1859175a5b3a2b3a0b3a0839853a3829532a061a051a68092b6a194a2b3a083b953a982a3829532a2b3a382983292b6a1859175a5b3a2b3b9539753a382953292b6a2b3b953a3829532816092b6b1756175a2b3b953b07295327120a3b8a2b792b6b896a7b3b953b853b253983271602160215076b5b375768380739563b0638753865382536352605275325032)) = box30493_6_gram58_run0 := by decide +kernel

private def box30493_6_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram58_run0.bind (run row30493Orientation.signs 32 0x913031ba91a4a194a982a3829032a280a1859175a5b3a2b3a0b3a0839853a3829532a061a051a68092b6a194a2b3a083b953a982a3829532a2b3a382983292b6a1859175a5b3a2b3b9539753a382953292b6a2b3b953a3829532816092b6))).map Grid.toRows)
private def box30493_6_gram58_run32 : Option (Grid 12) := box30493_6_gram58_run32Rows.map Grid.ofRows
private theorem box30493_6_gram58_run32_eq : (box30493_6_gram58_run0.bind (run row30493Orientation.signs 32 0x913031ba91a4a194a982a3829032a280a1859175a5b3a2b3a0b3a0839853a3829532a061a051a68092b6a194a2b3a083b953a982a3829532a2b3a382983292b6a1859175a5b3a2b3b9539753a382953292b6a2b3b953a3829532816092b6)) = box30493_6_gram58_run32 := by decide +kernel

private def box30493_6_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram58_run32.bind (run row30493Orientation.signs 15 0x913031ba91a4a194a982a3829032a280a1859175a5b3a2b3a0b3a0839853))).map Grid.toRows)
private def box30493_6_gram58_run64 : Option (Grid 12) := box30493_6_gram58_run64Rows.map Grid.ofRows
private theorem box30493_6_gram58_run64_eq : (box30493_6_gram58_run32.bind (run row30493Orientation.signs 15 0x913031ba91a4a194a982a3829032a280a1859175a5b3a2b3a0b3a0839853)) = box30493_6_gram58_run64 := by decide +kernel

private theorem box30493_6_gram58_run : box30493_6_gram54_right.bind (run row30493Orientation.signs 79 0x913031ba91a4a194a982a3829032a280a1859175a5b3a2b3a0b3a0839853a3829532a061a051a68092b6a194a2b3a083b953a982a3829532a2b3a382983292b6a1859175a5b3a2b3b9539753a382953292b6a2b3b953a3829532816092b6b1756175a2b3b953b07295327120a3b8a2b792b6b896a7b3b953b853b253983271602160215076b5b375768380739563b0638753865382536352605275325032) = box30493_6_gram58_run64 :=
  run_from_eq row30493Orientation.signs 32 47 0x913031ba91a4a194a982a3829032a280a1859175a5b3a2b3a0b3a0839853a3829532a061a051a68092b6a194a2b3a083b953a982a3829532a2b3a382983292b6a1859175a5b3a2b3b9539753a382953292b6a2b3b953a3829532816092b6b1756175a2b3b953b07295327120a3b8a2b792b6b896a7b3b953b853b253983271602160215076b5b375768380739563b0638753865382536352605275325032 box30493_6_gram58_run0_eq (run_from_eq row30493Orientation.signs 32 15 0x913031ba91a4a194a982a3829032a280a1859175a5b3a2b3a0b3a0839853a3829532a061a051a68092b6a194a2b3a083b953a982a3829532a2b3a382983292b6a1859175a5b3a2b3b9539753a382953292b6a2b3b953a3829532816092b6 box30493_6_gram58_run32_eq (box30493_6_gram58_run64_eq))

def box30493_6_gram58 : Tree 12 := .close 79 0x913031ba91a4a194a982a3829032a280a1859175a5b3a2b3a0b3a0839853a3829532a061a051a68092b6a194a2b3a083b953a982a3829532a2b3a382983292b6a1859175a5b3a2b3b9539753a382953292b6a2b3b953a3829532816092b6b1756175a2b3b953b07295327120a3b8a2b792b6b896a7b3b953b853b253983271602160215076b5b375768380739563b0638753865382536352605275325032
private theorem box30493_6_gram58_checked : box30493_6_gram58.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram54_right = true :=
  Tree.checkToFrom_close_eq box30493_6_gram58_run (by decide +kernel)

def box30493_6_gram54 : Tree 12 := .split 1 0x7032 3 5 (-78285928836312) box30493_6_gram55 box30493_6_gram58
private theorem box30493_6_gram54_checked : box30493_6_gram54.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram53_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram54_run box30493_6_gram54_left_eq box30493_6_gram54_right_eq box30493_6_gram55_checked box30493_6_gram58_checked

private theorem box30493_6_gram59_run : box30493_6_gram53_right.bind (run row30493Orientation.signs 0 0x0) = box30493_6_gram53_right :=
  run_from_zero row30493Orientation.signs 0 box30493_6_gram53_right

private def box30493_6_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram53_right 0 0 3 5 (-78285928836312) false).map Grid.toRows)
private def box30493_6_gram59_left : Option (Grid 12) := box30493_6_gram59_leftRows.map Grid.ofRows
private theorem box30493_6_gram59_left_eq : splitChild? row30493Orientation.signs box30493_6_gram53_right 0 0 3 5 (-78285928836312) false = box30493_6_gram59_left := by decide +kernel

private def box30493_6_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram53_right 0 0 3 5 (-78285928836312) true).map Grid.toRows)
private def box30493_6_gram59_right : Option (Grid 12) := box30493_6_gram59_rightRows.map Grid.ofRows
private theorem box30493_6_gram59_right_eq : splitChild? row30493Orientation.signs box30493_6_gram53_right 0 0 3 5 (-78285928836312) true = box30493_6_gram59_right := by decide +kernel

private theorem box30493_6_gram60_run : box30493_6_gram59_left.bind (run row30493Orientation.signs 0 0x0) = box30493_6_gram59_left :=
  run_from_zero row30493Orientation.signs 0 box30493_6_gram59_left

private def box30493_6_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram59_left 0 0 2 3 (84108110911343) false).map Grid.toRows)
private def box30493_6_gram60_left : Option (Grid 12) := box30493_6_gram60_leftRows.map Grid.ofRows
private theorem box30493_6_gram60_left_eq : splitChild? row30493Orientation.signs box30493_6_gram59_left 0 0 2 3 (84108110911343) false = box30493_6_gram60_left := by decide +kernel

private def box30493_6_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram59_left 0 0 2 3 (84108110911343) true).map Grid.toRows)
private def box30493_6_gram60_right : Option (Grid 12) := box30493_6_gram60_rightRows.map Grid.ofRows
private theorem box30493_6_gram60_right_eq : splitChild? row30493Orientation.signs box30493_6_gram59_left 0 0 2 3 (84108110911343) true = box30493_6_gram60_right := by decide +kernel

private def box30493_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram60_left.bind (run row30493Orientation.signs 32 0x31ba319691a4a194a982a280a2b3a1b3a0b3a083a382a061a6b3a2b3a382a6b0a680a2b3a083a382a041a185b17591756175a5b3a2b3a28340318160812071203120a3b89783b8539853b253983276324051b860b1602150b375b0758073956387538653825363526052753270325032))).map Grid.toRows)
private def box30493_6_gram61_run0 : Option (Grid 12) := box30493_6_gram61_run0Rows.map Grid.ofRows
private theorem box30493_6_gram61_run0_eq : (box30493_6_gram60_left.bind (run row30493Orientation.signs 32 0x31ba319691a4a194a982a280a2b3a1b3a0b3a083a382a061a6b3a2b3a382a6b0a680a2b3a083a382a041a185b17591756175a5b3a2b3a28340318160812071203120a3b89783b8539853b253983276324051b860b1602150b375b0758073956387538653825363526052753270325032)) = box30493_6_gram61_run0 := by decide +kernel

private def box30493_6_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram61_run0.bind (run row30493Orientation.signs 24 0x31ba319691a4a194a982a280a2b3a1b3a0b3a083a382a061a6b3a2b3a382a6b0a680a2b3a083a382a041a185b1759175))).map Grid.toRows)
private def box30493_6_gram61_run32 : Option (Grid 12) := box30493_6_gram61_run32Rows.map Grid.ofRows
private theorem box30493_6_gram61_run32_eq : (box30493_6_gram61_run0.bind (run row30493Orientation.signs 24 0x31ba319691a4a194a982a280a2b3a1b3a0b3a083a382a061a6b3a2b3a382a6b0a680a2b3a083a382a041a185b1759175)) = box30493_6_gram61_run32 := by decide +kernel

private theorem box30493_6_gram61_run : box30493_6_gram60_left.bind (run row30493Orientation.signs 56 0x31ba319691a4a194a982a280a2b3a1b3a0b3a083a382a061a6b3a2b3a382a6b0a680a2b3a083a382a041a185b17591756175a5b3a2b3a28340318160812071203120a3b89783b8539853b253983276324051b860b1602150b375b0758073956387538653825363526052753270325032) = box30493_6_gram61_run32 :=
  run_from_eq row30493Orientation.signs 32 24 0x31ba319691a4a194a982a280a2b3a1b3a0b3a083a382a061a6b3a2b3a382a6b0a680a2b3a083a382a041a185b17591756175a5b3a2b3a28340318160812071203120a3b89783b8539853b253983276324051b860b1602150b375b0758073956387538653825363526052753270325032 box30493_6_gram61_run0_eq (box30493_6_gram61_run32_eq)

def box30493_6_gram61 : Tree 12 := .close 56 0x31ba319691a4a194a982a280a2b3a1b3a0b3a083a382a061a6b3a2b3a382a6b0a680a2b3a083a382a041a185b17591756175a5b3a2b3a28340318160812071203120a3b89783b8539853b253983276324051b860b1602150b375b0758073956387538653825363526052753270325032
private theorem box30493_6_gram61_checked : box30493_6_gram61.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram60_left = true :=
  Tree.checkToFrom_close_eq box30493_6_gram61_run (by decide +kernel)

private def box30493_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram60_right.bind (run row30493Orientation.signs 32 0x31966385618591a4a194a982a94186b0b8a0a280a160a0b8b0a89286a2b3a061a6b086b0b8a0a061a6b0a076a761a061a6b0a083a041a18591756175a5b34031a6808160812071203120a3b88073b8539853b253873276324051b8602150b375b0759783807395638753865376538253635260529832753270325032))).map Grid.toRows)
private def box30493_6_gram62_run0 : Option (Grid 12) := box30493_6_gram62_run0Rows.map Grid.ofRows
private theorem box30493_6_gram62_run0_eq : (box30493_6_gram60_right.bind (run row30493Orientation.signs 32 0x31966385618591a4a194a982a94186b0b8a0a280a160a0b8b0a89286a2b3a061a6b086b0b8a0a061a6b0a076a761a061a6b0a083a041a18591756175a5b34031a6808160812071203120a3b88073b8539853b253873276324051b8602150b375b0759783807395638753865376538253635260529832753270325032)) = box30493_6_gram62_run0 := by decide +kernel

private def box30493_6_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram62_run0.bind (run row30493Orientation.signs 30 0x31966385618591a4a194a982a94186b0b8a0a280a160a0b8b0a89286a2b3a061a6b086b0b8a0a061a6b0a076a761a061a6b0a083a041a18591756175))).map Grid.toRows)
private def box30493_6_gram62_run32 : Option (Grid 12) := box30493_6_gram62_run32Rows.map Grid.ofRows
private theorem box30493_6_gram62_run32_eq : (box30493_6_gram62_run0.bind (run row30493Orientation.signs 30 0x31966385618591a4a194a982a94186b0b8a0a280a160a0b8b0a89286a2b3a061a6b086b0b8a0a061a6b0a076a761a061a6b0a083a041a18591756175)) = box30493_6_gram62_run32 := by decide +kernel

private theorem box30493_6_gram62_run : box30493_6_gram60_right.bind (run row30493Orientation.signs 62 0x31966385618591a4a194a982a94186b0b8a0a280a160a0b8b0a89286a2b3a061a6b086b0b8a0a061a6b0a076a761a061a6b0a083a041a18591756175a5b34031a6808160812071203120a3b88073b8539853b253873276324051b8602150b375b0759783807395638753865376538253635260529832753270325032) = box30493_6_gram62_run32 :=
  run_from_eq row30493Orientation.signs 32 30 0x31966385618591a4a194a982a94186b0b8a0a280a160a0b8b0a89286a2b3a061a6b086b0b8a0a061a6b0a076a761a061a6b0a083a041a18591756175a5b34031a6808160812071203120a3b88073b8539853b253873276324051b8602150b375b0759783807395638753865376538253635260529832753270325032 box30493_6_gram62_run0_eq (box30493_6_gram62_run32_eq)

def box30493_6_gram62 : Tree 12 := .close 62 0x31966385618591a4a194a982a94186b0b8a0a280a160a0b8b0a89286a2b3a061a6b086b0b8a0a061a6b0a076a761a061a6b0a083a041a18591756175a5b34031a6808160812071203120a3b88073b8539853b253873276324051b8602150b375b0759783807395638753865376538253635260529832753270325032
private theorem box30493_6_gram62_checked : box30493_6_gram62.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram60_right = true :=
  Tree.checkToFrom_close_eq box30493_6_gram62_run (by decide +kernel)

def box30493_6_gram60 : Tree 12 := .split 0 0x0 2 3 (84108110911343) box30493_6_gram61 box30493_6_gram62
private theorem box30493_6_gram60_checked : box30493_6_gram60.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram59_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram60_run box30493_6_gram60_left_eq box30493_6_gram60_right_eq box30493_6_gram61_checked box30493_6_gram62_checked

private def box30493_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram59_right.bind (run row30493Orientation.signs 9 0xa2b7a7b3b8539853b253b375956363527532))).map Grid.toRows)
private def box30493_6_gram63_run0 : Option (Grid 12) := box30493_6_gram63_run0Rows.map Grid.ofRows
private theorem box30493_6_gram63_run0_eq : (box30493_6_gram59_right.bind (run row30493Orientation.signs 9 0xa2b7a7b3b8539853b253b375956363527532)) = box30493_6_gram63_run0 := by decide +kernel

private theorem box30493_6_gram63_run : box30493_6_gram59_right.bind (run row30493Orientation.signs 9 0xa2b7a7b3b8539853b253b375956363527532) = box30493_6_gram63_run0 :=
  box30493_6_gram63_run0_eq

private def box30493_6_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram63_run0 0 0 2 3 (84108110911343) false).map Grid.toRows)
private def box30493_6_gram63_left : Option (Grid 12) := box30493_6_gram63_leftRows.map Grid.ofRows
private theorem box30493_6_gram63_left_eq : splitChild? row30493Orientation.signs box30493_6_gram63_run0 0 0 2 3 (84108110911343) false = box30493_6_gram63_left := by decide +kernel

private def box30493_6_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram63_run0 0 0 2 3 (84108110911343) true).map Grid.toRows)
private def box30493_6_gram63_right : Option (Grid 12) := box30493_6_gram63_rightRows.map Grid.ofRows
private theorem box30493_6_gram63_right_eq : splitChild? row30493Orientation.signs box30493_6_gram63_run0 0 0 2 3 (84108110911343) true = box30493_6_gram63_right := by decide +kernel

private def box30493_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram63_left.bind (run row30493Orientation.signs 32 0xb1a4a194a1b3a982b431a280b450b194a2b3a0b3a083a38243915481a0518160a5b7a185b17591756175a5b3a2b38492a3824281403181607160812071203120421092b6a2b38073b953985397538492763240514031316021503120a3b8b896b975b375b07595639753875386537653b253825321536352605298329532753270325032))).map Grid.toRows)
private def box30493_6_gram64_run0 : Option (Grid 12) := box30493_6_gram64_run0Rows.map Grid.ofRows
private theorem box30493_6_gram64_run0_eq : (box30493_6_gram63_left.bind (run row30493Orientation.signs 32 0xb1a4a194a1b3a982b431a280b450b194a2b3a0b3a083a38243915481a0518160a5b7a185b17591756175a5b3a2b38492a3824281403181607160812071203120421092b6a2b38073b953985397538492763240514031316021503120a3b8b896b975b375b07595639753875386537653b253825321536352605298329532753270325032)) = box30493_6_gram64_run0 := by decide +kernel

private def box30493_6_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram64_run0.bind (run row30493Orientation.signs 32 0xb1a4a194a1b3a982b431a280b450b194a2b3a0b3a083a38243915481a0518160a5b7a185b17591756175a5b3a2b38492a3824281403181607160812071203120421092b6))).map Grid.toRows)
private def box30493_6_gram64_run32 : Option (Grid 12) := box30493_6_gram64_run32Rows.map Grid.ofRows
private theorem box30493_6_gram64_run32_eq : (box30493_6_gram64_run0.bind (run row30493Orientation.signs 32 0xb1a4a194a1b3a982b431a280b450b194a2b3a0b3a083a38243915481a0518160a5b7a185b17591756175a5b3a2b38492a3824281403181607160812071203120421092b6)) = box30493_6_gram64_run32 := by decide +kernel

private def box30493_6_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram64_run32.bind (run row30493Orientation.signs 2 0xb1a4a194))).map Grid.toRows)
private def box30493_6_gram64_run64 : Option (Grid 12) := box30493_6_gram64_run64Rows.map Grid.ofRows
private theorem box30493_6_gram64_run64_eq : (box30493_6_gram64_run32.bind (run row30493Orientation.signs 2 0xb1a4a194)) = box30493_6_gram64_run64 := by decide +kernel

private theorem box30493_6_gram64_run : box30493_6_gram63_left.bind (run row30493Orientation.signs 66 0xb1a4a194a1b3a982b431a280b450b194a2b3a0b3a083a38243915481a0518160a5b7a185b17591756175a5b3a2b38492a3824281403181607160812071203120421092b6a2b38073b953985397538492763240514031316021503120a3b8b896b975b375b07595639753875386537653b253825321536352605298329532753270325032) = box30493_6_gram64_run64 :=
  run_from_eq row30493Orientation.signs 32 34 0xb1a4a194a1b3a982b431a280b450b194a2b3a0b3a083a38243915481a0518160a5b7a185b17591756175a5b3a2b38492a3824281403181607160812071203120421092b6a2b38073b953985397538492763240514031316021503120a3b8b896b975b375b07595639753875386537653b253825321536352605298329532753270325032 box30493_6_gram64_run0_eq (run_from_eq row30493Orientation.signs 32 2 0xb1a4a194a1b3a982b431a280b450b194a2b3a0b3a083a38243915481a0518160a5b7a185b17591756175a5b3a2b38492a3824281403181607160812071203120421092b6 box30493_6_gram64_run32_eq (box30493_6_gram64_run64_eq))

def box30493_6_gram64 : Tree 12 := .close 66 0xb1a4a194a1b3a982b431a280b450b194a2b3a0b3a083a38243915481a0518160a5b7a185b17591756175a5b3a2b38492a3824281403181607160812071203120421092b6a2b38073b953985397538492763240514031316021503120a3b8b896b975b375b07595639753875386537653b253825321536352605298329532753270325032
private theorem box30493_6_gram64_checked : box30493_6_gram64.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram63_left = true :=
  Tree.checkToFrom_close_eq box30493_6_gram64_run (by decide +kernel)

private def box30493_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram63_right.bind (run row30493Orientation.signs 32 0x81baa1b771b5b1a4a194a982b481b8a0a280a760a2b3a0b3a061b431a6b0a076b194a6b3a3824391a051a6b0a6808160b450a5b7a185b17591756175a7b3a5b3a2b3a0835481a04140318160812071203120a3b892b6a1856175a5b3b953b8539853849276324051b860816071602150a3b8b896b975b375b075978380739563875386537653825342536352605298329532753270325032))).map Grid.toRows)
private def box30493_6_gram65_run0 : Option (Grid 12) := box30493_6_gram65_run0Rows.map Grid.ofRows
private theorem box30493_6_gram65_run0_eq : (box30493_6_gram63_right.bind (run row30493Orientation.signs 32 0x81baa1b771b5b1a4a194a982b481b8a0a280a760a2b3a0b3a061b431a6b0a076b194a6b3a3824391a051a6b0a6808160b450a5b7a185b17591756175a7b3a5b3a2b3a0835481a04140318160812071203120a3b892b6a1856175a5b3b953b8539853849276324051b860816071602150a3b8b896b975b375b075978380739563875386537653825342536352605298329532753270325032)) = box30493_6_gram65_run0 := by decide +kernel

private def box30493_6_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram65_run0.bind (run row30493Orientation.signs 32 0x81baa1b771b5b1a4a194a982b481b8a0a280a760a2b3a0b3a061b431a6b0a076b194a6b3a3824391a051a6b0a6808160b450a5b7a185b17591756175a7b3a5b3a2b3a0835481a04140318160812071203120a3b892b6a185))).map Grid.toRows)
private def box30493_6_gram65_run32 : Option (Grid 12) := box30493_6_gram65_run32Rows.map Grid.ofRows
private theorem box30493_6_gram65_run32_eq : (box30493_6_gram65_run0.bind (run row30493Orientation.signs 32 0x81baa1b771b5b1a4a194a982b481b8a0a280a760a2b3a0b3a061b431a6b0a076b194a6b3a3824391a051a6b0a6808160b450a5b7a185b17591756175a7b3a5b3a2b3a0835481a04140318160812071203120a3b892b6a185)) = box30493_6_gram65_run32 := by decide +kernel

private def box30493_6_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram65_run32.bind (run row30493Orientation.signs 12 0x81baa1b771b5b1a4a194a982b481b8a0a280a760a2b3a0b3))).map Grid.toRows)
private def box30493_6_gram65_run64 : Option (Grid 12) := box30493_6_gram65_run64Rows.map Grid.ofRows
private theorem box30493_6_gram65_run64_eq : (box30493_6_gram65_run32.bind (run row30493Orientation.signs 12 0x81baa1b771b5b1a4a194a982b481b8a0a280a760a2b3a0b3)) = box30493_6_gram65_run64 := by decide +kernel

private theorem box30493_6_gram65_run : box30493_6_gram63_right.bind (run row30493Orientation.signs 76 0x81baa1b771b5b1a4a194a982b481b8a0a280a760a2b3a0b3a061b431a6b0a076b194a6b3a3824391a051a6b0a6808160b450a5b7a185b17591756175a7b3a5b3a2b3a0835481a04140318160812071203120a3b892b6a1856175a5b3b953b8539853849276324051b860816071602150a3b8b896b975b375b075978380739563875386537653825342536352605298329532753270325032) = box30493_6_gram65_run64 :=
  run_from_eq row30493Orientation.signs 32 44 0x81baa1b771b5b1a4a194a982b481b8a0a280a760a2b3a0b3a061b431a6b0a076b194a6b3a3824391a051a6b0a6808160b450a5b7a185b17591756175a7b3a5b3a2b3a0835481a04140318160812071203120a3b892b6a1856175a5b3b953b8539853849276324051b860816071602150a3b8b896b975b375b075978380739563875386537653825342536352605298329532753270325032 box30493_6_gram65_run0_eq (run_from_eq row30493Orientation.signs 32 12 0x81baa1b771b5b1a4a194a982b481b8a0a280a760a2b3a0b3a061b431a6b0a076b194a6b3a3824391a051a6b0a6808160b450a5b7a185b17591756175a7b3a5b3a2b3a0835481a04140318160812071203120a3b892b6a185 box30493_6_gram65_run32_eq (box30493_6_gram65_run64_eq))

def box30493_6_gram65 : Tree 12 := .close 76 0x81baa1b771b5b1a4a194a982b481b8a0a280a760a2b3a0b3a061b431a6b0a076b194a6b3a3824391a051a6b0a6808160b450a5b7a185b17591756175a7b3a5b3a2b3a0835481a04140318160812071203120a3b892b6a1856175a5b3b953b8539853849276324051b860816071602150a3b8b896b975b375b075978380739563875386537653825342536352605298329532753270325032
private theorem box30493_6_gram65_checked : box30493_6_gram65.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram63_right = true :=
  Tree.checkToFrom_close_eq box30493_6_gram65_run (by decide +kernel)

def box30493_6_gram63 : Tree 12 := .split 9 0xa2b7a7b3b8539853b253b375956363527532 2 3 (84108110911343) box30493_6_gram64 box30493_6_gram65
private theorem box30493_6_gram63_checked : box30493_6_gram63.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram59_right = true :=
  Tree.checkToFrom_split_eq box30493_6_gram63_run box30493_6_gram63_left_eq box30493_6_gram63_right_eq box30493_6_gram64_checked box30493_6_gram65_checked

def box30493_6_gram59 : Tree 12 := .split 0 0x0 3 5 (-78285928836312) box30493_6_gram60 box30493_6_gram63
private theorem box30493_6_gram59_checked : box30493_6_gram59.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram53_right = true :=
  Tree.checkToFrom_split_eq box30493_6_gram59_run box30493_6_gram59_left_eq box30493_6_gram59_right_eq box30493_6_gram60_checked box30493_6_gram63_checked

def box30493_6_gram53 : Tree 12 := .split 1 0x8720 2 3 (78285928836310) box30493_6_gram54 box30493_6_gram59
theorem box30493_6_gram53_checked : box30493_6_gram53.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram31_right = true :=
  Tree.checkToFrom_split_eq box30493_6_gram53_run box30493_6_gram53_left_eq box30493_6_gram53_right_eq box30493_6_gram54_checked box30493_6_gram59_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
