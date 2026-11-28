module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box02.Bounds

/-! # Gram checks for row 11663 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11663_2_gram54_run : box11663_2_gram53_left.bind (run row11663Orientation.signs 0 0x0) = box11663_2_gram53_left :=
  run_from_zero row11663Orientation.signs 0 box11663_2_gram53_left

private def box11663_2_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram53_left 0 0 3 11 (63039195157742) false).map Grid.toRows)
private def box11663_2_gram54_left : Option (Grid 12) := box11663_2_gram54_leftRows.map Grid.ofRows
private theorem box11663_2_gram54_left_eq : splitChild? row11663Orientation.signs box11663_2_gram53_left 0 0 3 11 (63039195157742) false = box11663_2_gram54_left := by decide +kernel

private def box11663_2_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram53_left 0 0 3 11 (63039195157742) true).map Grid.toRows)
private def box11663_2_gram54_right : Option (Grid 12) := box11663_2_gram54_rightRows.map Grid.ofRows
private theorem box11663_2_gram54_right_eq : splitChild? row11663Orientation.signs box11663_2_gram53_left 0 0 3 11 (63039195157742) true = box11663_2_gram54_right := by decide +kernel

private def box11663_2_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram54_left.bind (run row11663Orientation.signs 5 0xb26332b0b263326060b3))).map Grid.toRows)
private def box11663_2_gram55_run0 : Option (Grid 12) := box11663_2_gram55_run0Rows.map Grid.ofRows
private theorem box11663_2_gram55_run0_eq : (box11663_2_gram54_left.bind (run row11663Orientation.signs 5 0xb26332b0b263326060b3)) = box11663_2_gram55_run0 := by decide +kernel

private theorem box11663_2_gram55_run : box11663_2_gram54_left.bind (run row11663Orientation.signs 5 0xb26332b0b263326060b3) = box11663_2_gram55_run0 :=
  box11663_2_gram55_run0_eq

private def box11663_2_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram55_run0 0 0 8 11 (-63039195157743) false).map Grid.toRows)
private def box11663_2_gram55_left : Option (Grid 12) := box11663_2_gram55_leftRows.map Grid.ofRows
private theorem box11663_2_gram55_left_eq : splitChild? row11663Orientation.signs box11663_2_gram55_run0 0 0 8 11 (-63039195157743) false = box11663_2_gram55_left := by decide +kernel

private def box11663_2_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram55_run0 0 0 8 11 (-63039195157743) true).map Grid.toRows)
private def box11663_2_gram55_right : Option (Grid 12) := box11663_2_gram55_rightRows.map Grid.ofRows
private theorem box11663_2_gram55_right_eq : splitChild? row11663Orientation.signs box11663_2_gram55_run0 0 0 8 11 (-63039195157743) true = box11663_2_gram55_right := by decide +kernel

private def box11663_2_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram55_left.bind (run row11663Orientation.signs 8 0xb26332b0b26332b093b6b26332b096b8))).map Grid.toRows)
private def box11663_2_gram56_run0 : Option (Grid 12) := box11663_2_gram56_run0Rows.map Grid.ofRows
private theorem box11663_2_gram56_run0_eq : (box11663_2_gram55_left.bind (run row11663Orientation.signs 8 0xb26332b0b26332b093b6b26332b096b8)) = box11663_2_gram56_run0 := by decide +kernel

private theorem box11663_2_gram56_run : box11663_2_gram55_left.bind (run row11663Orientation.signs 8 0xb26332b0b26332b093b6b26332b096b8) = box11663_2_gram56_run0 :=
  box11663_2_gram56_run0_eq

private def box11663_2_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram56_run0 0 0 0 11 (88882288865599) false).map Grid.toRows)
private def box11663_2_gram56_left : Option (Grid 12) := box11663_2_gram56_leftRows.map Grid.ofRows
private theorem box11663_2_gram56_left_eq : splitChild? row11663Orientation.signs box11663_2_gram56_run0 0 0 0 11 (88882288865599) false = box11663_2_gram56_left := by decide +kernel

private def box11663_2_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram56_run0 0 0 0 11 (88882288865599) true).map Grid.toRows)
private def box11663_2_gram56_right : Option (Grid 12) := box11663_2_gram56_rightRows.map Grid.ofRows
private theorem box11663_2_gram56_right_eq : splitChild? row11663Orientation.signs box11663_2_gram56_run0 0 0 0 11 (88882288865599) true = box11663_2_gram56_right := by decide +kernel

private def box11663_2_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram56_left.bind (run row11663Orientation.signs 2 0xb26332b0))).map Grid.toRows)
private def box11663_2_gram57_run0 : Option (Grid 12) := box11663_2_gram57_run0Rows.map Grid.ofRows
private theorem box11663_2_gram57_run0_eq : (box11663_2_gram56_left.bind (run row11663Orientation.signs 2 0xb26332b0)) = box11663_2_gram57_run0 := by decide +kernel

private theorem box11663_2_gram57_run : box11663_2_gram56_left.bind (run row11663Orientation.signs 2 0xb26332b0) = box11663_2_gram57_run0 :=
  box11663_2_gram57_run0_eq

private def box11663_2_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram57_run0 0 0 3 11 (39396362540814) false).map Grid.toRows)
private def box11663_2_gram57_left : Option (Grid 12) := box11663_2_gram57_leftRows.map Grid.ofRows
private theorem box11663_2_gram57_left_eq : splitChild? row11663Orientation.signs box11663_2_gram57_run0 0 0 3 11 (39396362540814) false = box11663_2_gram57_left := by decide +kernel

private def box11663_2_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram57_run0 0 0 3 11 (39396362540814) true).map Grid.toRows)
private def box11663_2_gram57_right : Option (Grid 12) := box11663_2_gram57_rightRows.map Grid.ofRows
private theorem box11663_2_gram57_right_eq : splitChild? row11663Orientation.signs box11663_2_gram57_run0 0 0 3 11 (39396362540814) true = box11663_2_gram57_right := by decide +kernel

private def box11663_2_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram57_left.bind (run row11663Orientation.signs 22 0xb82181b98193b1329132932132b0213092b6928682b39183b26332b093b893b682b681b3b26332b0b230b130))).map Grid.toRows)
private def box11663_2_gram58_run0 : Option (Grid 12) := box11663_2_gram58_run0Rows.map Grid.ofRows
private theorem box11663_2_gram58_run0_eq : (box11663_2_gram57_left.bind (run row11663Orientation.signs 22 0xb82181b98193b1329132932132b0213092b6928682b39183b26332b093b893b682b681b3b26332b0b230b130)) = box11663_2_gram58_run0 := by decide +kernel

private theorem box11663_2_gram58_run : box11663_2_gram57_left.bind (run row11663Orientation.signs 22 0xb82181b98193b1329132932132b0213092b6928682b39183b26332b093b893b682b681b3b26332b0b230b130) = box11663_2_gram58_run0 :=
  box11663_2_gram58_run0_eq

def box11663_2_gram58 : Tree 12 := .close 22 0xb82181b98193b1329132932132b0213092b6928682b39183b26332b093b893b682b681b3b26332b0b230b130
private theorem box11663_2_gram58_checked : box11663_2_gram58.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram57_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram58_run (by decide +kernel)

private def box11663_2_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram57_right.bind (run row11663Orientation.signs 6 0x82b690b681b3b26332b0b130))).map Grid.toRows)
private def box11663_2_gram59_run0 : Option (Grid 12) := box11663_2_gram59_run0Rows.map Grid.ofRows
private theorem box11663_2_gram59_run0_eq : (box11663_2_gram57_right.bind (run row11663Orientation.signs 6 0x82b690b681b3b26332b0b130)) = box11663_2_gram59_run0 := by decide +kernel

private theorem box11663_2_gram59_run : box11663_2_gram57_right.bind (run row11663Orientation.signs 6 0x82b690b681b3b26332b0b130) = box11663_2_gram59_run0 :=
  box11663_2_gram59_run0_eq

private def box11663_2_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram59_run0 0 0 8 11 (-86682027774671) false).map Grid.toRows)
private def box11663_2_gram59_left : Option (Grid 12) := box11663_2_gram59_leftRows.map Grid.ofRows
private theorem box11663_2_gram59_left_eq : splitChild? row11663Orientation.signs box11663_2_gram59_run0 0 0 8 11 (-86682027774671) false = box11663_2_gram59_left := by decide +kernel

private def box11663_2_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram59_run0 0 0 8 11 (-86682027774671) true).map Grid.toRows)
private def box11663_2_gram59_right : Option (Grid 12) := box11663_2_gram59_rightRows.map Grid.ofRows
private theorem box11663_2_gram59_right_eq : splitChild? row11663Orientation.signs box11663_2_gram59_run0 0 0 8 11 (-86682027774671) true = box11663_2_gram59_right := by decide +kernel

private def box11663_2_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram59_left.bind (run row11663Orientation.signs 19 0x9231932132b09130213093b890b893b680b692869183b263603282b032b096b863b860b881b3))).map Grid.toRows)
private def box11663_2_gram60_run0 : Option (Grid 12) := box11663_2_gram60_run0Rows.map Grid.ofRows
private theorem box11663_2_gram60_run0_eq : (box11663_2_gram59_left.bind (run row11663Orientation.signs 19 0x9231932132b09130213093b890b893b680b692869183b263603282b032b096b863b860b881b3)) = box11663_2_gram60_run0 := by decide +kernel

private theorem box11663_2_gram60_run : box11663_2_gram59_left.bind (run row11663Orientation.signs 19 0x9231932132b09130213093b890b893b680b692869183b263603282b032b096b863b860b881b3) = box11663_2_gram60_run0 :=
  box11663_2_gram60_run0_eq

def box11663_2_gram60 : Tree 12 := .close 19 0x9231932132b09130213093b890b893b680b692869183b263603282b032b096b863b860b881b3
private theorem box11663_2_gram60_checked : box11663_2_gram60.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram59_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram60_run (by decide +kernel)

private def box11663_2_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram59_right.bind (run row11663Orientation.signs 19 0x21b9928682b3b263b1929132923132b0213093b893b692869183b26332b096b863b8b28682b3))).map Grid.toRows)
private def box11663_2_gram61_run0 : Option (Grid 12) := box11663_2_gram61_run0Rows.map Grid.ofRows
private theorem box11663_2_gram61_run0_eq : (box11663_2_gram59_right.bind (run row11663Orientation.signs 19 0x21b9928682b3b263b1929132923132b0213093b893b692869183b26332b096b863b8b28682b3)) = box11663_2_gram61_run0 := by decide +kernel

private theorem box11663_2_gram61_run : box11663_2_gram59_right.bind (run row11663Orientation.signs 19 0x21b9928682b3b263b1929132923132b0213093b893b692869183b26332b096b863b8b28682b3) = box11663_2_gram61_run0 :=
  box11663_2_gram61_run0_eq

def box11663_2_gram61 : Tree 12 := .close 19 0x21b9928682b3b263b1929132923132b0213093b893b692869183b26332b096b863b8b28682b3
private theorem box11663_2_gram61_checked : box11663_2_gram61.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram59_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram61_run (by decide +kernel)

def box11663_2_gram59 : Tree 12 := .split 6 0x82b690b681b3b26332b0b130 8 11 (-86682027774671) box11663_2_gram60 box11663_2_gram61
private theorem box11663_2_gram59_checked : box11663_2_gram59.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram57_right = true :=
  Tree.checkToFrom_split_eq box11663_2_gram59_run box11663_2_gram59_left_eq box11663_2_gram59_right_eq box11663_2_gram60_checked box11663_2_gram61_checked

def box11663_2_gram57 : Tree 12 := .split 2 0xb26332b0 3 11 (39396362540814) box11663_2_gram58 box11663_2_gram59
private theorem box11663_2_gram57_checked : box11663_2_gram57.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram56_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram57_run box11663_2_gram57_left_eq box11663_2_gram57_right_eq box11663_2_gram58_checked box11663_2_gram59_checked

private def box11663_2_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram56_right.bind (run row11663Orientation.signs 32 0xb192b132923132b0b2302130b32092b893b692b691b621b6b26363b232b0b230b3206198b263b1328132613232b061302130b32082b391832183b26381b282b032b0b230b1302130b32082b6b26332b0b230b320b263603232b0b230))).map Grid.toRows)
private def box11663_2_gram62_run0 : Option (Grid 12) := box11663_2_gram62_run0Rows.map Grid.ofRows
private theorem box11663_2_gram62_run0_eq : (box11663_2_gram56_right.bind (run row11663Orientation.signs 32 0xb192b132923132b0b2302130b32092b893b692b691b621b6b26363b232b0b230b3206198b263b1328132613232b061302130b32082b391832183b26381b282b032b0b230b1302130b32082b6b26332b0b230b320b263603232b0b230)) = box11663_2_gram62_run0 := by decide +kernel

private def box11663_2_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram62_run0.bind (run row11663Orientation.signs 14 0xb192b132923132b0b2302130b32092b893b692b691b621b6b26363b2))).map Grid.toRows)
private def box11663_2_gram62_run32 : Option (Grid 12) := box11663_2_gram62_run32Rows.map Grid.ofRows
private theorem box11663_2_gram62_run32_eq : (box11663_2_gram62_run0.bind (run row11663Orientation.signs 14 0xb192b132923132b0b2302130b32092b893b692b691b621b6b26363b2)) = box11663_2_gram62_run32 := by decide +kernel

private theorem box11663_2_gram62_run : box11663_2_gram56_right.bind (run row11663Orientation.signs 46 0xb192b132923132b0b2302130b32092b893b692b691b621b6b26363b232b0b230b3206198b263b1328132613232b061302130b32082b391832183b26381b282b032b0b230b1302130b32082b6b26332b0b230b320b263603232b0b230) = box11663_2_gram62_run32 :=
  run_from_eq row11663Orientation.signs 32 14 0xb192b132923132b0b2302130b32092b893b692b691b621b6b26363b232b0b230b3206198b263b1328132613232b061302130b32082b391832183b26381b282b032b0b230b1302130b32082b6b26332b0b230b320b263603232b0b230 box11663_2_gram62_run0_eq (box11663_2_gram62_run32_eq)

def box11663_2_gram62 : Tree 12 := .close 46 0xb192b132923132b0b2302130b32092b893b692b691b621b6b26363b232b0b230b3206198b263b1328132613232b061302130b32082b391832183b26381b282b032b0b230b1302130b32082b6b26332b0b230b320b263603232b0b230
private theorem box11663_2_gram62_checked : box11663_2_gram62.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram56_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram62_run (by decide +kernel)

def box11663_2_gram56 : Tree 12 := .split 8 0xb26332b0b26332b093b6b26332b096b8 0 11 (88882288865599) box11663_2_gram57 box11663_2_gram62
private theorem box11663_2_gram56_checked : box11663_2_gram56.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram55_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram56_run box11663_2_gram56_left_eq box11663_2_gram56_right_eq box11663_2_gram57_checked box11663_2_gram62_checked

private def box11663_2_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram55_right.bind (run row11663Orientation.signs 32 0x819691868193816361329321213032106198928682b3b2638163216391326132923121303210639861989286819381632163613232b0213096b893b86398619882b6b89681939183b2638163613232b06130213096b893b860b86398b896b263603232b096b893b86398b896b26332b096b893b893b6b896b26332b096b8b26332b0))).map Grid.toRows)
private def box11663_2_gram63_run0 : Option (Grid 12) := box11663_2_gram63_run0Rows.map Grid.ofRows
private theorem box11663_2_gram63_run0_eq : (box11663_2_gram55_right.bind (run row11663Orientation.signs 32 0x819691868193816361329321213032106198928682b3b2638163216391326132923121303210639861989286819381632163613232b0213096b893b86398619882b6b89681939183b2638163613232b06130213096b893b860b86398b896b263603232b096b893b86398b896b26332b096b893b893b6b896b26332b096b8b26332b0)) = box11663_2_gram63_run0 := by decide +kernel

private def box11663_2_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram63_run0.bind (run row11663Orientation.signs 32 0x819691868193816361329321213032106198928682b3b2638163216391326132923121303210639861989286819381632163613232b0213096b893b86398619882b6))).map Grid.toRows)
private def box11663_2_gram63_run32 : Option (Grid 12) := box11663_2_gram63_run32Rows.map Grid.ofRows
private theorem box11663_2_gram63_run32_eq : (box11663_2_gram63_run0.bind (run row11663Orientation.signs 32 0x819691868193816361329321213032106198928682b3b2638163216391326132923121303210639861989286819381632163613232b0213096b893b86398619882b6)) = box11663_2_gram63_run32 := by decide +kernel

private def box11663_2_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram63_run32.bind (run row11663Orientation.signs 1 0x8196))).map Grid.toRows)
private def box11663_2_gram63_run64 : Option (Grid 12) := box11663_2_gram63_run64Rows.map Grid.ofRows
private theorem box11663_2_gram63_run64_eq : (box11663_2_gram63_run32.bind (run row11663Orientation.signs 1 0x8196)) = box11663_2_gram63_run64 := by decide +kernel

private theorem box11663_2_gram63_run : box11663_2_gram55_right.bind (run row11663Orientation.signs 65 0x819691868193816361329321213032106198928682b3b2638163216391326132923121303210639861989286819381632163613232b0213096b893b86398619882b6b89681939183b2638163613232b06130213096b893b860b86398b896b263603232b096b893b86398b896b26332b096b893b893b6b896b26332b096b8b26332b0) = box11663_2_gram63_run64 :=
  run_from_eq row11663Orientation.signs 32 33 0x819691868193816361329321213032106198928682b3b2638163216391326132923121303210639861989286819381632163613232b0213096b893b86398619882b6b89681939183b2638163613232b06130213096b893b860b86398b896b263603232b096b893b86398b896b26332b096b893b893b6b896b26332b096b8b26332b0 box11663_2_gram63_run0_eq (run_from_eq row11663Orientation.signs 32 1 0x819691868193816361329321213032106198928682b3b2638163216391326132923121303210639861989286819381632163613232b0213096b893b86398619882b6 box11663_2_gram63_run32_eq (box11663_2_gram63_run64_eq))

def box11663_2_gram63 : Tree 12 := .close 65 0x819691868193816361329321213032106198928682b3b2638163216391326132923121303210639861989286819381632163613232b0213096b893b86398619882b6b89681939183b2638163613232b06130213096b893b860b86398b896b263603232b096b893b86398b896b26332b096b893b893b6b896b26332b096b8b26332b0
private theorem box11663_2_gram63_checked : box11663_2_gram63.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram55_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram63_run (by decide +kernel)

def box11663_2_gram55 : Tree 12 := .split 5 0xb26332b0b263326060b3 8 11 (-63039195157743) box11663_2_gram56 box11663_2_gram63
private theorem box11663_2_gram55_checked : box11663_2_gram55.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram54_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram55_run box11663_2_gram55_left_eq box11663_2_gram55_right_eq box11663_2_gram56_checked box11663_2_gram63_checked

private def box11663_2_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram54_right.bind (run row11663Orientation.signs 2 0xb263b130))).map Grid.toRows)
private def box11663_2_gram64_run0 : Option (Grid 12) := box11663_2_gram64_run0Rows.map Grid.ofRows
private theorem box11663_2_gram64_run0_eq : (box11663_2_gram54_right.bind (run row11663Orientation.signs 2 0xb263b130)) = box11663_2_gram64_run0 := by decide +kernel

private theorem box11663_2_gram64_run : box11663_2_gram54_right.bind (run row11663Orientation.signs 2 0xb263b130) = box11663_2_gram64_run0 :=
  box11663_2_gram64_run0_eq

private def box11663_2_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram64_run0 0 0 8 11 (-63039195157743) false).map Grid.toRows)
private def box11663_2_gram64_left : Option (Grid 12) := box11663_2_gram64_leftRows.map Grid.ofRows
private theorem box11663_2_gram64_left_eq : splitChild? row11663Orientation.signs box11663_2_gram64_run0 0 0 8 11 (-63039195157743) false = box11663_2_gram64_left := by decide +kernel

private def box11663_2_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram64_run0 0 0 8 11 (-63039195157743) true).map Grid.toRows)
private def box11663_2_gram64_right : Option (Grid 12) := box11663_2_gram64_rightRows.map Grid.ofRows
private theorem box11663_2_gram64_right_eq : splitChild? row11663Orientation.signs box11663_2_gram64_run0 0 0 8 11 (-63039195157743) true = box11663_2_gram64_right := by decide +kernel

private def box11663_2_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram64_left.bind (run row11663Orientation.signs 2 0x96b882b6))).map Grid.toRows)
private def box11663_2_gram65_run0 : Option (Grid 12) := box11663_2_gram65_run0Rows.map Grid.ofRows
private theorem box11663_2_gram65_run0_eq : (box11663_2_gram64_left.bind (run row11663Orientation.signs 2 0x96b882b6)) = box11663_2_gram65_run0 := by decide +kernel

private theorem box11663_2_gram65_run : box11663_2_gram64_left.bind (run row11663Orientation.signs 2 0x96b882b6) = box11663_2_gram65_run0 :=
  box11663_2_gram65_run0_eq

private def box11663_2_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram65_run0 0 0 0 11 (88882288865599) false).map Grid.toRows)
private def box11663_2_gram65_left : Option (Grid 12) := box11663_2_gram65_leftRows.map Grid.ofRows
private theorem box11663_2_gram65_left_eq : splitChild? row11663Orientation.signs box11663_2_gram65_run0 0 0 0 11 (88882288865599) false = box11663_2_gram65_left := by decide +kernel

private def box11663_2_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram65_run0 0 0 0 11 (88882288865599) true).map Grid.toRows)
private def box11663_2_gram65_right : Option (Grid 12) := box11663_2_gram65_rightRows.map Grid.ofRows
private theorem box11663_2_gram65_right_eq : splitChild? row11663Orientation.signs box11663_2_gram65_run0 0 0 0 11 (88882288865599) true = box11663_2_gram65_right := by decide +kernel

private def box11663_2_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram65_left.bind (run row11663Orientation.signs 3 0x6032326090b6))).map Grid.toRows)
private def box11663_2_gram66_run0 : Option (Grid 12) := box11663_2_gram66_run0Rows.map Grid.ofRows
private theorem box11663_2_gram66_run0_eq : (box11663_2_gram65_left.bind (run row11663Orientation.signs 3 0x6032326090b6)) = box11663_2_gram66_run0 := by decide +kernel

private theorem box11663_2_gram66_run : box11663_2_gram65_left.bind (run row11663Orientation.signs 3 0x6032326090b6) = box11663_2_gram66_run0 :=
  box11663_2_gram66_run0_eq

private def box11663_2_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram66_run0 0 0 3 11 (86682027774670) false).map Grid.toRows)
private def box11663_2_gram66_left : Option (Grid 12) := box11663_2_gram66_leftRows.map Grid.ofRows
private theorem box11663_2_gram66_left_eq : splitChild? row11663Orientation.signs box11663_2_gram66_run0 0 0 3 11 (86682027774670) false = box11663_2_gram66_left := by decide +kernel

private def box11663_2_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram66_run0 0 0 3 11 (86682027774670) true).map Grid.toRows)
private def box11663_2_gram66_right : Option (Grid 12) := box11663_2_gram66_rightRows.map Grid.ofRows
private theorem box11663_2_gram66_right_eq : splitChild? row11663Orientation.signs box11663_2_gram66_run0 0 0 3 11 (86682027774670) true = box11663_2_gram66_right := by decide +kernel

private def box11663_2_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram66_left.bind (run row11663Orientation.signs 3 0x81b361b3b130))).map Grid.toRows)
private def box11663_2_gram67_run0 : Option (Grid 12) := box11663_2_gram67_run0Rows.map Grid.ofRows
private theorem box11663_2_gram67_run0_eq : (box11663_2_gram66_left.bind (run row11663Orientation.signs 3 0x81b361b3b130)) = box11663_2_gram67_run0 := by decide +kernel

private theorem box11663_2_gram67_run : box11663_2_gram66_left.bind (run row11663Orientation.signs 3 0x81b361b3b130) = box11663_2_gram67_run0 :=
  box11663_2_gram67_run0_eq

private def box11663_2_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram67_run0 0 0 8 11 (-86682027774671) false).map Grid.toRows)
private def box11663_2_gram67_left : Option (Grid 12) := box11663_2_gram67_leftRows.map Grid.ofRows
private theorem box11663_2_gram67_left_eq : splitChild? row11663Orientation.signs box11663_2_gram67_run0 0 0 8 11 (-86682027774671) false = box11663_2_gram67_left := by decide +kernel

private def box11663_2_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram67_run0 0 0 8 11 (-86682027774671) true).map Grid.toRows)
private def box11663_2_gram67_right : Option (Grid 12) := box11663_2_gram67_rightRows.map Grid.ofRows
private theorem box11663_2_gram67_right_eq : splitChild? row11663Orientation.signs box11663_2_gram67_run0 0 0 8 11 (-86682027774671) true = box11663_2_gram67_right := by decide +kernel

private def box11663_2_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram67_left.bind (run row11663Orientation.signs 20 0x61b9b19891b6613232b0213081b9b1986198b286918382b032b09380b26096b890b860b881b380b3))).map Grid.toRows)
private def box11663_2_gram68_run0 : Option (Grid 12) := box11663_2_gram68_run0Rows.map Grid.ofRows
private theorem box11663_2_gram68_run0_eq : (box11663_2_gram67_left.bind (run row11663Orientation.signs 20 0x61b9b19891b6613232b0213081b9b1986198b286918382b032b09380b26096b890b860b881b380b3)) = box11663_2_gram68_run0 := by decide +kernel

private theorem box11663_2_gram68_run : box11663_2_gram67_left.bind (run row11663Orientation.signs 20 0x61b9b19891b6613232b0213081b9b1986198b286918382b032b09380b26096b890b860b881b380b3) = box11663_2_gram68_run0 :=
  box11663_2_gram68_run0_eq

def box11663_2_gram68 : Tree 12 := .close 20 0x61b9b19891b6613232b0213081b9b1986198b286918382b032b09380b26096b890b860b881b380b3
private theorem box11663_2_gram68_checked : box11663_2_gram68.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram67_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram68_run (by decide +kernel)

private def box11663_2_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram67_right.bind (run row11663Orientation.signs 32 0x90629632603292319031932191302130321021b993b86098b286928693b291329231903182b032b091302130b2869286903182b032b091b6b286918382b0619893b69183b26332b09380b26096b893b863b890b860b8))).map Grid.toRows)
private def box11663_2_gram69_run0 : Option (Grid 12) := box11663_2_gram69_run0Rows.map Grid.ofRows
private theorem box11663_2_gram69_run0_eq : (box11663_2_gram67_right.bind (run row11663Orientation.signs 32 0x90629632603292319031932191302130321021b993b86098b286928693b291329231903182b032b091302130b2869286903182b032b091b6b286918382b0619893b69183b26332b09380b26096b893b863b890b860b8)) = box11663_2_gram69_run0 := by decide +kernel

private def box11663_2_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram69_run0.bind (run row11663Orientation.signs 11 0x90629632603292319031932191302130321021b993b8))).map Grid.toRows)
private def box11663_2_gram69_run32 : Option (Grid 12) := box11663_2_gram69_run32Rows.map Grid.ofRows
private theorem box11663_2_gram69_run32_eq : (box11663_2_gram69_run0.bind (run row11663Orientation.signs 11 0x90629632603292319031932191302130321021b993b8)) = box11663_2_gram69_run32 := by decide +kernel

private theorem box11663_2_gram69_run : box11663_2_gram67_right.bind (run row11663Orientation.signs 43 0x90629632603292319031932191302130321021b993b86098b286928693b291329231903182b032b091302130b2869286903182b032b091b6b286918382b0619893b69183b26332b09380b26096b893b863b890b860b8) = box11663_2_gram69_run32 :=
  run_from_eq row11663Orientation.signs 32 11 0x90629632603292319031932191302130321021b993b86098b286928693b291329231903182b032b091302130b2869286903182b032b091b6b286918382b0619893b69183b26332b09380b26096b893b863b890b860b8 box11663_2_gram69_run0_eq (box11663_2_gram69_run32_eq)

def box11663_2_gram69 : Tree 12 := .close 43 0x90629632603292319031932191302130321021b993b86098b286928693b291329231903182b032b091302130b2869286903182b032b091b6b286918382b0619893b69183b26332b09380b26096b893b863b890b860b8
private theorem box11663_2_gram69_checked : box11663_2_gram69.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram67_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram69_run (by decide +kernel)

def box11663_2_gram67 : Tree 12 := .split 3 0x81b361b3b130 8 11 (-86682027774671) box11663_2_gram68 box11663_2_gram69
private theorem box11663_2_gram67_checked : box11663_2_gram67.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram66_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram67_run box11663_2_gram67_left_eq box11663_2_gram67_right_eq box11663_2_gram68_checked box11663_2_gram69_checked

private def box11663_2_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram66_right.bind (run row11663Orientation.signs 31 0x41b991b8b4988491b481843181b9b19891b681b9b198619881b991b661706198918371837083603293803260873090b860b887b376b381b380b370b3b130))).map Grid.toRows)
private def box11663_2_gram70_run0 : Option (Grid 12) := box11663_2_gram70_run0Rows.map Grid.ofRows
private theorem box11663_2_gram70_run0_eq : (box11663_2_gram66_right.bind (run row11663Orientation.signs 31 0x41b991b8b4988491b481843181b9b19891b681b9b198619881b991b661706198918371837083603293803260873090b860b887b376b381b380b370b3b130)) = box11663_2_gram70_run0 := by decide +kernel

private theorem box11663_2_gram70_run : box11663_2_gram66_right.bind (run row11663Orientation.signs 31 0x41b991b8b4988491b481843181b9b19891b681b9b198619881b991b661706198918371837083603293803260873090b860b887b376b381b380b370b3b130) = box11663_2_gram70_run0 :=
  box11663_2_gram70_run0_eq

def box11663_2_gram70 : Tree 12 := .close 31 0x41b991b8b4988491b481843181b9b19891b681b9b198619881b991b661706198918371837083603293803260873090b860b887b376b381b380b370b3b130
private theorem box11663_2_gram70_checked : box11663_2_gram70.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram66_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram70_run (by decide +kernel)

def box11663_2_gram66 : Tree 12 := .split 3 0x6032326090b6 3 11 (86682027774670) box11663_2_gram67 box11663_2_gram70
private theorem box11663_2_gram66_checked : box11663_2_gram66.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram65_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram66_run box11663_2_gram66_left_eq box11663_2_gram66_right_eq box11663_2_gram67_checked box11663_2_gram70_checked

private def box11663_2_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram65_right.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_2_gram71_run0 : Option (Grid 12) := box11663_2_gram71_run0Rows.map Grid.ofRows
private theorem box11663_2_gram71_run0_eq : (box11663_2_gram65_right.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_2_gram71_run0 := by decide +kernel

private theorem box11663_2_gram71_run : box11663_2_gram65_right.bind (run row11663Orientation.signs 1 0x90b6) = box11663_2_gram71_run0 :=
  box11663_2_gram71_run0_eq

private def box11663_2_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram71_run0 0 0 3 11 (86682027774670) false).map Grid.toRows)
private def box11663_2_gram71_left : Option (Grid 12) := box11663_2_gram71_leftRows.map Grid.ofRows
private theorem box11663_2_gram71_left_eq : splitChild? row11663Orientation.signs box11663_2_gram71_run0 0 0 3 11 (86682027774670) false = box11663_2_gram71_left := by decide +kernel

private def box11663_2_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram71_run0 0 0 3 11 (86682027774670) true).map Grid.toRows)
private def box11663_2_gram71_right : Option (Grid 12) := box11663_2_gram71_rightRows.map Grid.ofRows
private theorem box11663_2_gram71_right_eq : splitChild? row11663Orientation.signs box11663_2_gram71_run0 0 0 3 11 (86682027774670) true = box11663_2_gram71_right := by decide +kernel

private def box11663_2_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram71_left.bind (run row11663Orientation.signs 18 0x213032b080b672b3b263603232b0b26372b032b0723082b670b360b3b26332b0b230b130))).map Grid.toRows)
private def box11663_2_gram72_run0 : Option (Grid 12) := box11663_2_gram72_run0Rows.map Grid.ofRows
private theorem box11663_2_gram72_run0_eq : (box11663_2_gram71_left.bind (run row11663Orientation.signs 18 0x213032b080b672b3b263603232b0b26372b032b0723082b670b360b3b26332b0b230b130)) = box11663_2_gram72_run0 := by decide +kernel

private theorem box11663_2_gram72_run : box11663_2_gram71_left.bind (run row11663Orientation.signs 18 0x213032b080b672b3b263603232b0b26372b032b0723082b670b360b3b26332b0b230b130) = box11663_2_gram72_run0 :=
  box11663_2_gram72_run0_eq

private def box11663_2_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram72_run0 0 0 8 11 (-86682027774671) false).map Grid.toRows)
private def box11663_2_gram72_left : Option (Grid 12) := box11663_2_gram72_leftRows.map Grid.ofRows
private theorem box11663_2_gram72_left_eq : splitChild? row11663Orientation.signs box11663_2_gram72_run0 0 0 8 11 (-86682027774671) false = box11663_2_gram72_left := by decide +kernel

private def box11663_2_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram72_run0 0 0 8 11 (-86682027774671) true).map Grid.toRows)
private def box11663_2_gram72_right : Option (Grid 12) := box11663_2_gram72_rightRows.map Grid.ofRows
private theorem box11663_2_gram72_right_eq : splitChild? row11663Orientation.signs box11663_2_gram72_run0 0 0 8 11 (-86682027774671) true = box11663_2_gram72_right := by decide +kernel

private def box11663_2_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram72_left.bind (run row11663Orientation.signs 13 0x61b991b8b19861989183613293808130613096b890b880b681b3))).map Grid.toRows)
private def box11663_2_gram73_run0 : Option (Grid 12) := box11663_2_gram73_run0Rows.map Grid.ofRows
private theorem box11663_2_gram73_run0_eq : (box11663_2_gram72_left.bind (run row11663Orientation.signs 13 0x61b991b8b19861989183613293808130613096b890b880b681b3)) = box11663_2_gram73_run0 := by decide +kernel

private theorem box11663_2_gram73_run : box11663_2_gram72_left.bind (run row11663Orientation.signs 13 0x61b991b8b19861989183613293808130613096b890b880b681b3) = box11663_2_gram73_run0 :=
  box11663_2_gram73_run0_eq

def box11663_2_gram73 : Tree 12 := .close 13 0x61b991b8b19861989183613293808130613096b890b880b681b3
private theorem box11663_2_gram73_checked : box11663_2_gram73.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram72_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram73_run (by decide +kernel)

private def box11663_2_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram72_right.bind (run row11663Orientation.signs 23 0x906292319031932121b993b893b29231913293b6928682b3b2639172978096b893b863b890b860b8928682b387b0))).map Grid.toRows)
private def box11663_2_gram74_run0 : Option (Grid 12) := box11663_2_gram74_run0Rows.map Grid.ofRows
private theorem box11663_2_gram74_run0_eq : (box11663_2_gram72_right.bind (run row11663Orientation.signs 23 0x906292319031932121b993b893b29231913293b6928682b3b2639172978096b893b863b890b860b8928682b387b0)) = box11663_2_gram74_run0 := by decide +kernel

private theorem box11663_2_gram74_run : box11663_2_gram72_right.bind (run row11663Orientation.signs 23 0x906292319031932121b993b893b29231913293b6928682b3b2639172978096b893b863b890b860b8928682b387b0) = box11663_2_gram74_run0 :=
  box11663_2_gram74_run0_eq

def box11663_2_gram74 : Tree 12 := .close 23 0x906292319031932121b993b893b29231913293b6928682b3b2639172978096b893b863b890b860b8928682b387b0
private theorem box11663_2_gram74_checked : box11663_2_gram74.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram72_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram74_run (by decide +kernel)

def box11663_2_gram72 : Tree 12 := .split 18 0x213032b080b672b3b263603232b0b26372b032b0723082b670b360b3b26332b0b230b130 8 11 (-86682027774671) box11663_2_gram73 box11663_2_gram74
private theorem box11663_2_gram72_checked : box11663_2_gram72.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram71_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram72_run box11663_2_gram72_left_eq box11663_2_gram72_right_eq box11663_2_gram73_checked box11663_2_gram74_checked

private def box11663_2_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram71_right.bind (run row11663Orientation.signs 27 0xb26332b0b26332b0b26332b0b26332b0b26332b0b26332b0b26332b0b26332b0b26332b0b26332b0b26332b082b687b360b3b26332b0))).map Grid.toRows)
private def box11663_2_gram75_run0 : Option (Grid 12) := box11663_2_gram75_run0Rows.map Grid.ofRows
private theorem box11663_2_gram75_run0_eq : (box11663_2_gram71_right.bind (run row11663Orientation.signs 27 0xb26332b0b26332b0b26332b0b26332b0b26332b0b26332b0b26332b0b26332b0b26332b0b26332b0b26332b082b687b360b3b26332b0)) = box11663_2_gram75_run0 := by decide +kernel

private theorem box11663_2_gram75_run : box11663_2_gram71_right.bind (run row11663Orientation.signs 27 0xb26332b0b26332b0b26332b0b26332b0b26332b0b26332b0b26332b0b26332b0b26332b0b26332b0b26332b082b687b360b3b26332b0) = box11663_2_gram75_run0 :=
  box11663_2_gram75_run0_eq

private def box11663_2_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram75_run0 0 0 8 11 (-86682027774671) false).map Grid.toRows)
private def box11663_2_gram75_left : Option (Grid 12) := box11663_2_gram75_leftRows.map Grid.ofRows
private theorem box11663_2_gram75_left_eq : splitChild? row11663Orientation.signs box11663_2_gram75_run0 0 0 8 11 (-86682027774671) false = box11663_2_gram75_left := by decide +kernel

private def box11663_2_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram75_run0 0 0 8 11 (-86682027774671) true).map Grid.toRows)
private def box11663_2_gram75_right : Option (Grid 12) := box11663_2_gram75_rightRows.map Grid.ofRows
private theorem box11663_2_gram75_right_eq : splitChild? row11663Orientation.signs box11663_2_gram75_run0 0 0 8 11 (-86682027774671) true = box11663_2_gram75_right := by decide +kernel

private def box11663_2_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram75_left.bind (run row11663Orientation.signs 32 0x3091903193809130931090b880b6b08660329031932132b093809130213090b880b6b2869286b08691839083603282b032b0938096b893b890b860b882b680b6b28681b3603282b0))).map Grid.toRows)
private def box11663_2_gram76_run0 : Option (Grid 12) := box11663_2_gram76_run0Rows.map Grid.ofRows
private theorem box11663_2_gram76_run0_eq : (box11663_2_gram75_left.bind (run row11663Orientation.signs 32 0x3091903193809130931090b880b6b08660329031932132b093809130213090b880b6b2869286b08691839083603282b032b0938096b893b890b860b882b680b6b28681b3603282b0)) = box11663_2_gram76_run0 := by decide +kernel

private def box11663_2_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram76_run0.bind (run row11663Orientation.signs 4 0x3091903193809130))).map Grid.toRows)
private def box11663_2_gram76_run32 : Option (Grid 12) := box11663_2_gram76_run32Rows.map Grid.ofRows
private theorem box11663_2_gram76_run32_eq : (box11663_2_gram76_run0.bind (run row11663Orientation.signs 4 0x3091903193809130)) = box11663_2_gram76_run32 := by decide +kernel

private theorem box11663_2_gram76_run : box11663_2_gram75_left.bind (run row11663Orientation.signs 36 0x3091903193809130931090b880b6b08660329031932132b093809130213090b880b6b2869286b08691839083603282b032b0938096b893b890b860b882b680b6b28681b3603282b0) = box11663_2_gram76_run32 :=
  run_from_eq row11663Orientation.signs 32 4 0x3091903193809130931090b880b6b08660329031932132b093809130213090b880b6b2869286b08691839083603282b032b0938096b893b890b860b882b680b6b28681b3603282b0 box11663_2_gram76_run0_eq (box11663_2_gram76_run32_eq)

def box11663_2_gram76 : Tree 12 := .close 36 0x3091903193809130931090b880b6b08660329031932132b093809130213090b880b6b2869286b08691839083603282b032b0938096b893b890b860b882b680b6b28681b3603282b0
private theorem box11663_2_gram76_checked : box11663_2_gram76.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram75_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram76_run (by decide +kernel)

private def box11663_2_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram75_right.bind (run row11663Orientation.signs 12 0x60b8b286928682b0b28682b0613096b893b8b286603282b0))).map Grid.toRows)
private def box11663_2_gram77_run0 : Option (Grid 12) := box11663_2_gram77_run0Rows.map Grid.ofRows
private theorem box11663_2_gram77_run0_eq : (box11663_2_gram75_right.bind (run row11663Orientation.signs 12 0x60b8b286928682b0b28682b0613096b893b8b286603282b0)) = box11663_2_gram77_run0 := by decide +kernel

private theorem box11663_2_gram77_run : box11663_2_gram75_right.bind (run row11663Orientation.signs 12 0x60b8b286928682b0b28682b0613096b893b8b286603282b0) = box11663_2_gram77_run0 :=
  box11663_2_gram77_run0_eq

private def box11663_2_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram77_run0 0 0 0 11 (108217939197884) false).map Grid.toRows)
private def box11663_2_gram77_left : Option (Grid 12) := box11663_2_gram77_leftRows.map Grid.ofRows
private theorem box11663_2_gram77_left_eq : splitChild? row11663Orientation.signs box11663_2_gram77_run0 0 0 0 11 (108217939197884) false = box11663_2_gram77_left := by decide +kernel

private def box11663_2_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram77_run0 0 0 0 11 (108217939197884) true).map Grid.toRows)
private def box11663_2_gram77_right : Option (Grid 12) := box11663_2_gram77_rightRows.map Grid.ofRows
private theorem box11663_2_gram77_right_eq : splitChild? row11663Orientation.signs box11663_2_gram77_run0 0 0 0 11 (108217939197884) true = box11663_2_gram77_right := by decide +kernel

private def box11663_2_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram77_left.bind (run row11663Orientation.signs 23 0x6321213061b921b96198913261329231932132b09380213090b880b6b286928681b39132603282b032b0b1302130))).map Grid.toRows)
private def box11663_2_gram78_run0 : Option (Grid 12) := box11663_2_gram78_run0Rows.map Grid.ofRows
private theorem box11663_2_gram78_run0_eq : (box11663_2_gram77_left.bind (run row11663Orientation.signs 23 0x6321213061b921b96198913261329231932132b09380213090b880b6b286928681b39132603282b032b0b1302130)) = box11663_2_gram78_run0 := by decide +kernel

private theorem box11663_2_gram78_run : box11663_2_gram77_left.bind (run row11663Orientation.signs 23 0x6321213061b921b96198913261329231932132b09380213090b880b6b286928681b39132603282b032b0b1302130) = box11663_2_gram78_run0 :=
  box11663_2_gram78_run0_eq

def box11663_2_gram78 : Tree 12 := .close 23 0x6321213061b921b96198913261329231932132b09380213090b880b6b286928681b39132603282b032b0b1302130
private theorem box11663_2_gram78_checked : box11663_2_gram78.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram77_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram78_run (by decide +kernel)

private def box11663_2_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram77_right.bind (run row11663Orientation.signs 32 0x65434352534265324361326153416321431061b9619853a791b642a56493a293429340932163a3926432613243917521932140219380213091b8619890b642a5519472b36493a2934293718390839132603243919231932187b072b032b093808130213090b860b880b6b286928681b370b39132603282b032b0b230b1302130))).map Grid.toRows)
private def box11663_2_gram79_run0 : Option (Grid 12) := box11663_2_gram79_run0Rows.map Grid.ofRows
private theorem box11663_2_gram79_run0_eq : (box11663_2_gram77_right.bind (run row11663Orientation.signs 32 0x65434352534265324361326153416321431061b9619853a791b642a56493a293429340932163a3926432613243917521932140219380213091b8619890b642a5519472b36493a2934293718390839132603243919231932187b072b032b093808130213090b860b880b6b286928681b370b39132603282b032b0b230b1302130)) = box11663_2_gram79_run0 := by decide +kernel

private def box11663_2_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram79_run0.bind (run row11663Orientation.signs 32 0x65434352534265324361326153416321431061b9619853a791b642a56493a293429340932163a3926432613243917521932140219380213091b8619890b642a5))).map Grid.toRows)
private def box11663_2_gram79_run32 : Option (Grid 12) := box11663_2_gram79_run32Rows.map Grid.ofRows
private theorem box11663_2_gram79_run32_eq : (box11663_2_gram79_run0.bind (run row11663Orientation.signs 32 0x65434352534265324361326153416321431061b9619853a791b642a56493a293429340932163a3926432613243917521932140219380213091b8619890b642a5)) = box11663_2_gram79_run32 := by decide +kernel

private theorem box11663_2_gram79_run : box11663_2_gram77_right.bind (run row11663Orientation.signs 64 0x65434352534265324361326153416321431061b9619853a791b642a56493a293429340932163a3926432613243917521932140219380213091b8619890b642a5519472b36493a2934293718390839132603243919231932187b072b032b093808130213090b860b880b6b286928681b370b39132603282b032b0b230b1302130) = box11663_2_gram79_run32 :=
  run_from_eq row11663Orientation.signs 32 32 0x65434352534265324361326153416321431061b9619853a791b642a56493a293429340932163a3926432613243917521932140219380213091b8619890b642a5519472b36493a2934293718390839132603243919231932187b072b032b093808130213090b860b880b6b286928681b370b39132603282b032b0b230b1302130 box11663_2_gram79_run0_eq (box11663_2_gram79_run32_eq)

def box11663_2_gram79 : Tree 12 := .close 64 0x65434352534265324361326153416321431061b9619853a791b642a56493a293429340932163a3926432613243917521932140219380213091b8619890b642a5519472b36493a2934293718390839132603243919231932187b072b032b093808130213090b860b880b6b286928681b370b39132603282b032b0b230b1302130
private theorem box11663_2_gram79_checked : box11663_2_gram79.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram77_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram79_run (by decide +kernel)

def box11663_2_gram77 : Tree 12 := .split 12 0x60b8b286928682b0b28682b0613096b893b8b286603282b0 0 11 (108217939197884) box11663_2_gram78 box11663_2_gram79
private theorem box11663_2_gram77_checked : box11663_2_gram77.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram75_right = true :=
  Tree.checkToFrom_split_eq box11663_2_gram77_run box11663_2_gram77_left_eq box11663_2_gram77_right_eq box11663_2_gram78_checked box11663_2_gram79_checked

def box11663_2_gram75 : Tree 12 := .split 27 0xb26332b0b26332b0b26332b0b26332b0b26332b0b26332b0b26332b0b26332b0b26332b0b26332b0b26332b082b687b360b3b26332b0 8 11 (-86682027774671) box11663_2_gram76 box11663_2_gram77
private theorem box11663_2_gram75_checked : box11663_2_gram75.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram71_right = true :=
  Tree.checkToFrom_split_eq box11663_2_gram75_run box11663_2_gram75_left_eq box11663_2_gram75_right_eq box11663_2_gram76_checked box11663_2_gram77_checked

def box11663_2_gram71 : Tree 12 := .split 1 0x90b6 3 11 (86682027774670) box11663_2_gram72 box11663_2_gram75
private theorem box11663_2_gram71_checked : box11663_2_gram71.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram65_right = true :=
  Tree.checkToFrom_split_eq box11663_2_gram71_run box11663_2_gram71_left_eq box11663_2_gram71_right_eq box11663_2_gram72_checked box11663_2_gram75_checked

def box11663_2_gram65 : Tree 12 := .split 2 0x96b882b6 0 11 (88882288865599) box11663_2_gram66 box11663_2_gram71
private theorem box11663_2_gram65_checked : box11663_2_gram65.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram64_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram65_run box11663_2_gram65_left_eq box11663_2_gram65_right_eq box11663_2_gram66_checked box11663_2_gram71_checked

private def box11663_2_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram64_right.bind (run row11663Orientation.signs 32 0x2096928660929062603292319031932132b091302130931092b682b690b6b296b096b263926360329231903132609130213093b8609890b6b896603290313260913096b893b890b863986098b896603290313260913096b893b890b860b8b896918396b893b893b692b6b89696b863b8b89681b396b8b89696b890b6b89696b8))).map Grid.toRows)
private def box11663_2_gram80_run0 : Option (Grid 12) := box11663_2_gram80_run0Rows.map Grid.ofRows
private theorem box11663_2_gram80_run0_eq : (box11663_2_gram64_right.bind (run row11663Orientation.signs 32 0x2096928660929062603292319031932132b091302130931092b682b690b6b296b096b263926360329231903132609130213093b8609890b6b896603290313260913096b893b890b863986098b896603290313260913096b893b890b860b8b896918396b893b893b692b6b89696b863b8b89681b396b8b89696b890b6b89696b8)) = box11663_2_gram80_run0 := by decide +kernel

private def box11663_2_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram80_run0.bind (run row11663Orientation.signs 32 0x2096928660929062603292319031932132b091302130931092b682b690b6b296b096b263926360329231903132609130213093b8609890b6b896603290313260))).map Grid.toRows)
private def box11663_2_gram80_run32 : Option (Grid 12) := box11663_2_gram80_run32Rows.map Grid.ofRows
private theorem box11663_2_gram80_run32_eq : (box11663_2_gram80_run0.bind (run row11663Orientation.signs 32 0x2096928660929062603292319031932132b091302130931092b682b690b6b296b096b263926360329231903132609130213093b8609890b6b896603290313260)) = box11663_2_gram80_run32 := by decide +kernel

private theorem box11663_2_gram80_run : box11663_2_gram64_right.bind (run row11663Orientation.signs 64 0x2096928660929062603292319031932132b091302130931092b682b690b6b296b096b263926360329231903132609130213093b8609890b6b896603290313260913096b893b890b863986098b896603290313260913096b893b890b860b8b896918396b893b893b692b6b89696b863b8b89681b396b8b89696b890b6b89696b8) = box11663_2_gram80_run32 :=
  run_from_eq row11663Orientation.signs 32 32 0x2096928660929062603292319031932132b091302130931092b682b690b6b296b096b263926360329231903132609130213093b8609890b6b896603290313260913096b893b890b863986098b896603290313260913096b893b890b860b8b896918396b893b893b692b6b89696b863b8b89681b396b8b89696b890b6b89696b8 box11663_2_gram80_run0_eq (box11663_2_gram80_run32_eq)

def box11663_2_gram80 : Tree 12 := .close 64 0x2096928660929062603292319031932132b091302130931092b682b690b6b296b096b263926360329231903132609130213093b8609890b6b896603290313260913096b893b890b863986098b896603290313260913096b893b890b860b8b896918396b893b893b692b6b89696b863b8b89681b396b8b89696b890b6b89696b8
private theorem box11663_2_gram80_checked : box11663_2_gram80.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram64_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram80_run (by decide +kernel)

def box11663_2_gram64 : Tree 12 := .split 2 0xb263b130 8 11 (-63039195157743) box11663_2_gram65 box11663_2_gram80
private theorem box11663_2_gram64_checked : box11663_2_gram64.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram54_right = true :=
  Tree.checkToFrom_split_eq box11663_2_gram64_run box11663_2_gram64_left_eq box11663_2_gram64_right_eq box11663_2_gram65_checked box11663_2_gram80_checked

def box11663_2_gram54 : Tree 12 := .split 0 0x0 3 11 (63039195157742) box11663_2_gram55 box11663_2_gram64
theorem box11663_2_gram54_checked : box11663_2_gram54.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram53_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram54_run box11663_2_gram54_left_eq box11663_2_gram54_right_eq box11663_2_gram55_checked box11663_2_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
