module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box15.Bounds

/-! # Gram checks for row 29424 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram24_right.bind (run row29424Orientation.signs 1 0x8462))).map Grid.toRows)
private def box29424_15_gram86_run0 : Option (Grid 12) := box29424_15_gram86_run0Rows.map Grid.ofRows
private theorem box29424_15_gram86_run0_eq : (box29424_15_gram24_right.bind (run row29424Orientation.signs 1 0x8462)) = box29424_15_gram86_run0 := by decide +kernel

private theorem box29424_15_gram86_run : box29424_15_gram24_right.bind (run row29424Orientation.signs 1 0x8462) = box29424_15_gram86_run0 :=
  box29424_15_gram86_run0_eq

private def box29424_15_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram86_run0 0 0 0 8 (171456403839935) false).map Grid.toRows)
private def box29424_15_gram86_left : Option (Grid 12) := box29424_15_gram86_leftRows.map Grid.ofRows
private theorem box29424_15_gram86_left_eq : splitChild? row29424Orientation.signs box29424_15_gram86_run0 0 0 0 8 (171456403839935) false = box29424_15_gram86_left := by decide +kernel

private def box29424_15_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram86_run0 0 0 0 8 (171456403839935) true).map Grid.toRows)
private def box29424_15_gram86_right : Option (Grid 12) := box29424_15_gram86_rightRows.map Grid.ofRows
private theorem box29424_15_gram86_right_eq : splitChild? row29424Orientation.signs box29424_15_gram86_run0 0 0 0 8 (171456403839935) true = box29424_15_gram86_right := by decide +kernel

private def box29424_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram86_left.bind (run row29424Orientation.signs 3 0x814081308420))).map Grid.toRows)
private def box29424_15_gram87_run0 : Option (Grid 12) := box29424_15_gram87_run0Rows.map Grid.ofRows
private theorem box29424_15_gram87_run0_eq : (box29424_15_gram86_left.bind (run row29424Orientation.signs 3 0x814081308420)) = box29424_15_gram87_run0 := by decide +kernel

private theorem box29424_15_gram87_run : box29424_15_gram86_left.bind (run row29424Orientation.signs 3 0x814081308420) = box29424_15_gram87_run0 :=
  box29424_15_gram87_run0_eq

private def box29424_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram87_run0 0 0 2 4 (-66452756886236) false).map Grid.toRows)
private def box29424_15_gram87_left : Option (Grid 12) := box29424_15_gram87_leftRows.map Grid.ofRows
private theorem box29424_15_gram87_left_eq : splitChild? row29424Orientation.signs box29424_15_gram87_run0 0 0 2 4 (-66452756886236) false = box29424_15_gram87_left := by decide +kernel

private def box29424_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram87_run0 0 0 2 4 (-66452756886236) true).map Grid.toRows)
private def box29424_15_gram87_right : Option (Grid 12) := box29424_15_gram87_rightRows.map Grid.ofRows
private theorem box29424_15_gram87_right_eq : splitChild? row29424Orientation.signs box29424_15_gram87_run0 0 0 2 4 (-66452756886236) true = box29424_15_gram87_right := by decide +kernel

private def box29424_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram87_left.bind (run row29424Orientation.signs 2 0x83418420))).map Grid.toRows)
private def box29424_15_gram88_run0 : Option (Grid 12) := box29424_15_gram88_run0Rows.map Grid.ofRows
private theorem box29424_15_gram88_run0_eq : (box29424_15_gram87_left.bind (run row29424Orientation.signs 2 0x83418420)) = box29424_15_gram88_run0 := by decide +kernel

private theorem box29424_15_gram88_run : box29424_15_gram87_left.bind (run row29424Orientation.signs 2 0x83418420) = box29424_15_gram88_run0 :=
  box29424_15_gram88_run0_eq

private def box29424_15_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram88_run0 0 0 0 8 (152335176935183) false).map Grid.toRows)
private def box29424_15_gram88_left : Option (Grid 12) := box29424_15_gram88_leftRows.map Grid.ofRows
private theorem box29424_15_gram88_left_eq : splitChild? row29424Orientation.signs box29424_15_gram88_run0 0 0 0 8 (152335176935183) false = box29424_15_gram88_left := by decide +kernel

private def box29424_15_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram88_run0 0 0 0 8 (152335176935183) true).map Grid.toRows)
private def box29424_15_gram88_right : Option (Grid 12) := box29424_15_gram88_rightRows.map Grid.ofRows
private theorem box29424_15_gram88_right_eq : splitChild? row29424Orientation.signs box29424_15_gram88_run0 0 0 0 8 (152335176935183) true = box29424_15_gram88_right := by decide +kernel

private def box29424_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram88_left.bind (run row29424Orientation.signs 25 0x423032109761973196217340714021303210617476427042913292814230213032103240214081302130a082328083408420))).map Grid.toRows)
private def box29424_15_gram89_run0 : Option (Grid 12) := box29424_15_gram89_run0Rows.map Grid.ofRows
private theorem box29424_15_gram89_run0_eq : (box29424_15_gram88_left.bind (run row29424Orientation.signs 25 0x423032109761973196217340714021303210617476427042913292814230213032103240214081302130a082328083408420)) = box29424_15_gram89_run0 := by decide +kernel

private theorem box29424_15_gram89_run : box29424_15_gram88_left.bind (run row29424Orientation.signs 25 0x423032109761973196217340714021303210617476427042913292814230213032103240214081302130a082328083408420) = box29424_15_gram89_run0 :=
  box29424_15_gram89_run0_eq

private def box29424_15_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram89_run0 0 0 2 4 (-93465920325677) false).map Grid.toRows)
private def box29424_15_gram89_left : Option (Grid 12) := box29424_15_gram89_leftRows.map Grid.ofRows
private theorem box29424_15_gram89_left_eq : splitChild? row29424Orientation.signs box29424_15_gram89_run0 0 0 2 4 (-93465920325677) false = box29424_15_gram89_left := by decide +kernel

private def box29424_15_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram89_run0 0 0 2 4 (-93465920325677) true).map Grid.toRows)
private def box29424_15_gram89_right : Option (Grid 12) := box29424_15_gram89_rightRows.map Grid.ofRows
private theorem box29424_15_gram89_right_eq : splitChild? row29424Orientation.signs box29424_15_gram89_run0 0 0 2 4 (-93465920325677) true = box29424_15_gram89_right := by decide +kernel

private def box29424_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram89_left.bind (run row29424Orientation.signs 32 0x9621a09863216021a97061749043a682973291329281862194217340714081203210a098a28761749043874276427042604291329281942160218740814021408420))).map Grid.toRows)
private def box29424_15_gram90_run0 : Option (Grid 12) := box29424_15_gram90_run0Rows.map Grid.ofRows
private theorem box29424_15_gram90_run0_eq : (box29424_15_gram89_left.bind (run row29424Orientation.signs 32 0x9621a09863216021a97061749043a682973291329281862194217340714081203210a098a28761749043874276427042604291329281942160218740814021408420)) = box29424_15_gram90_run0 := by decide +kernel

private def box29424_15_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram90_run0.bind (run row29424Orientation.signs 1 0x9621))).map Grid.toRows)
private def box29424_15_gram90_run32 : Option (Grid 12) := box29424_15_gram90_run32Rows.map Grid.ofRows
private theorem box29424_15_gram90_run32_eq : (box29424_15_gram90_run0.bind (run row29424Orientation.signs 1 0x9621)) = box29424_15_gram90_run32 := by decide +kernel

private theorem box29424_15_gram90_run : box29424_15_gram89_left.bind (run row29424Orientation.signs 33 0x9621a09863216021a97061749043a682973291329281862194217340714081203210a098a28761749043874276427042604291329281942160218740814021408420) = box29424_15_gram90_run32 :=
  run_from_eq row29424Orientation.signs 32 1 0x9621a09863216021a97061749043a682973291329281862194217340714081203210a098a28761749043874276427042604291329281942160218740814021408420 box29424_15_gram90_run0_eq (box29424_15_gram90_run32_eq)

private def box29424_15_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram90_run32 0 0 0 8 (142774563482807) false).map Grid.toRows)
private def box29424_15_gram90_left : Option (Grid 12) := box29424_15_gram90_leftRows.map Grid.ofRows
private theorem box29424_15_gram90_left_eq : splitChild? row29424Orientation.signs box29424_15_gram90_run32 0 0 0 8 (142774563482807) false = box29424_15_gram90_left := by decide +kernel

private def box29424_15_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram90_run32 0 0 0 8 (142774563482807) true).map Grid.toRows)
private def box29424_15_gram90_right : Option (Grid 12) := box29424_15_gram90_rightRows.map Grid.ofRows
private theorem box29424_15_gram90_right_eq : splitChild? row29424Orientation.signs box29424_15_gram90_run32 0 0 0 8 (142774563482807) true = box29424_15_gram90_right := by decide +kernel

private def box29424_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram90_left.bind (run row29424Orientation.signs 18 0xa470a370a398a098b396a08490439621a470a09892819421a97091329281814084208120))).map Grid.toRows)
private def box29424_15_gram91_run0 : Option (Grid 12) := box29424_15_gram91_run0Rows.map Grid.ofRows
private theorem box29424_15_gram91_run0_eq : (box29424_15_gram90_left.bind (run row29424Orientation.signs 18 0xa470a370a398a098b396a08490439621a470a09892819421a97091329281814084208120)) = box29424_15_gram91_run0 := by decide +kernel

private theorem box29424_15_gram91_run : box29424_15_gram90_left.bind (run row29424Orientation.signs 18 0xa470a370a398a098b396a08490439621a470a09892819421a97091329281814084208120) = box29424_15_gram91_run0 :=
  box29424_15_gram91_run0_eq

private def box29424_15_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram91_run0 0 0 2 4 (-98247531072274) false).map Grid.toRows)
private def box29424_15_gram91_left : Option (Grid 12) := box29424_15_gram91_leftRows.map Grid.ofRows
private theorem box29424_15_gram91_left_eq : splitChild? row29424Orientation.signs box29424_15_gram91_run0 0 0 2 4 (-98247531072274) false = box29424_15_gram91_left := by decide +kernel

private def box29424_15_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram91_run0 0 0 2 4 (-98247531072274) true).map Grid.toRows)
private def box29424_15_gram91_right : Option (Grid 12) := box29424_15_gram91_rightRows.map Grid.ofRows
private theorem box29424_15_gram91_right_eq : splitChild? row29424Orientation.signs box29424_15_gram91_run0 0 0 2 4 (-98247531072274) true = box29424_15_gram91_right := by decide +kernel

private def box29424_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram91_left.bind (run row29424Orientation.signs 32 0x9281923191b6b1a56174ba73b763968186216321a37073407140a098b397a186a0846174a673b763904376427042973291329281942163213240814021408420))).map Grid.toRows)
private def box29424_15_gram92_run0 : Option (Grid 12) := box29424_15_gram92_run0Rows.map Grid.ofRows
private theorem box29424_15_gram92_run0_eq : (box29424_15_gram91_left.bind (run row29424Orientation.signs 32 0x9281923191b6b1a56174ba73b763968186216321a37073407140a098b397a186a0846174a673b763904376427042973291329281942163213240814021408420)) = box29424_15_gram92_run0 := by decide +kernel

private theorem box29424_15_gram92_run : box29424_15_gram91_left.bind (run row29424Orientation.signs 32 0x9281923191b6b1a56174ba73b763968186216321a37073407140a098b397a186a0846174a673b763904376427042973291329281942163213240814021408420) = box29424_15_gram92_run0 :=
  box29424_15_gram92_run0_eq

def box29424_15_gram92 : Tree 12 := .close 32 0x9281923191b6b1a56174ba73b763968186216321a37073407140a098b397a186a0846174a673b763904376427042973291329281942163213240814021408420
private theorem box29424_15_gram92_checked : box29424_15_gram92.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram91_left = true :=
  Tree.checkToFrom_close_eq box29424_15_gram92_run (by decide +kernel)

private def box29424_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram91_right.bind (run row29424Orientation.signs 29 0x61b991b6b1a5ba73b7639132928196216321a370734081203210b397a087a1866174a673b7638742764270429732928163213240814021408420))).map Grid.toRows)
private def box29424_15_gram93_run0 : Option (Grid 12) := box29424_15_gram93_run0Rows.map Grid.ofRows
private theorem box29424_15_gram93_run0_eq : (box29424_15_gram91_right.bind (run row29424Orientation.signs 29 0x61b991b6b1a5ba73b7639132928196216321a370734081203210b397a087a1866174a673b7638742764270429732928163213240814021408420)) = box29424_15_gram93_run0 := by decide +kernel

private theorem box29424_15_gram93_run : box29424_15_gram91_right.bind (run row29424Orientation.signs 29 0x61b991b6b1a5ba73b7639132928196216321a370734081203210b397a087a1866174a673b7638742764270429732928163213240814021408420) = box29424_15_gram93_run0 :=
  box29424_15_gram93_run0_eq

def box29424_15_gram93 : Tree 12 := .close 29 0x61b991b6b1a5ba73b7639132928196216321a370734081203210b397a087a1866174a673b7638742764270429732928163213240814021408420
private theorem box29424_15_gram93_checked : box29424_15_gram93.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram91_right = true :=
  Tree.checkToFrom_close_eq box29424_15_gram93_run (by decide +kernel)

def box29424_15_gram91 : Tree 12 := .split 18 0xa470a370a398a098b396a08490439621a470a09892819421a97091329281814084208120 2 4 (-98247531072274) box29424_15_gram92 box29424_15_gram93
private theorem box29424_15_gram91_checked : box29424_15_gram91.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram90_left = true :=
  Tree.checkToFrom_split_eq box29424_15_gram91_run box29424_15_gram91_left_eq box29424_15_gram91_right_eq box29424_15_gram92_checked box29424_15_gram93_checked

private def box29424_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram90_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73b763b392b2919681a371b261a186a1b5b1a5ba73b763b392b1929281b261a670a398b196a186b1a5a084ba73b7636321a970a670a470a370a398a098b397a186a0846174b76390439732913292819421a970a670a47073407140a098a087b39670828742973291329032968192818621814084208320))).map Grid.toRows)
private def box29424_15_gram94_run0 : Option (Grid 12) := box29424_15_gram94_run0Rows.map Grid.ofRows
private theorem box29424_15_gram94_run0_eq : (box29424_15_gram90_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73b763b392b2919681a371b261a186a1b5b1a5ba73b763b392b1929281b261a670a398b196a186b1a5a084ba73b7636321a970a670a470a370a398a098b397a186a0846174b76390439732913292819421a970a670a47073407140a098a087b39670828742973291329032968192818621814084208320)) = box29424_15_gram94_run0 := by decide +kernel

private def box29424_15_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram94_run0.bind (run row29424Orientation.signs 30 0x91b6b1a5ba73b763b392b2919681a371b261a186a1b5b1a5ba73b763b392b1929281b261a670a398b196a186b1a5a084ba73b7636321a970a670a470))).map Grid.toRows)
private def box29424_15_gram94_run32 : Option (Grid 12) := box29424_15_gram94_run32Rows.map Grid.ofRows
private theorem box29424_15_gram94_run32_eq : (box29424_15_gram94_run0.bind (run row29424Orientation.signs 30 0x91b6b1a5ba73b763b392b2919681a371b261a186a1b5b1a5ba73b763b392b1929281b261a670a398b196a186b1a5a084ba73b7636321a970a670a470)) = box29424_15_gram94_run32 := by decide +kernel

private theorem box29424_15_gram94_run : box29424_15_gram90_right.bind (run row29424Orientation.signs 62 0x91b6b1a5ba73b763b392b2919681a371b261a186a1b5b1a5ba73b763b392b1929281b261a670a398b196a186b1a5a084ba73b7636321a970a670a470a370a398a098b397a186a0846174b76390439732913292819421a970a670a47073407140a098a087b39670828742973291329032968192818621814084208320) = box29424_15_gram94_run32 :=
  run_from_eq row29424Orientation.signs 32 30 0x91b6b1a5ba73b763b392b2919681a371b261a186a1b5b1a5ba73b763b392b1929281b261a670a398b196a186b1a5a084ba73b7636321a970a670a470a370a398a098b397a186a0846174b76390439732913292819421a970a670a47073407140a098a087b39670828742973291329032968192818621814084208320 box29424_15_gram94_run0_eq (box29424_15_gram94_run32_eq)

def box29424_15_gram94 : Tree 12 := .close 62 0x91b6b1a5ba73b763b392b2919681a371b261a186a1b5b1a5ba73b763b392b1929281b261a670a398b196a186b1a5a084ba73b7636321a970a670a470a370a398a098b397a186a0846174b76390439732913292819421a970a670a47073407140a098a087b39670828742973291329032968192818621814084208320
private theorem box29424_15_gram94_checked : box29424_15_gram94.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram90_right = true :=
  Tree.checkToFrom_close_eq box29424_15_gram94_run (by decide +kernel)

def box29424_15_gram90 : Tree 12 := .split 33 0x9621a09863216021a97061749043a682973291329281862194217340714081203210a098a28761749043874276427042604291329281942160218740814021408420 0 8 (142774563482807) box29424_15_gram91 box29424_15_gram94
private theorem box29424_15_gram90_checked : box29424_15_gram90.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram89_left = true :=
  Tree.checkToFrom_split_eq box29424_15_gram90_run box29424_15_gram90_left_eq box29424_15_gram90_right_eq box29424_15_gram91_checked box29424_15_gram94_checked

private def box29424_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram89_right.bind (run row29424Orientation.signs 9 0x403242312130321021303120321032402140))).map Grid.toRows)
private def box29424_15_gram95_run0 : Option (Grid 12) := box29424_15_gram95_run0Rows.map Grid.ofRows
private theorem box29424_15_gram95_run0_eq : (box29424_15_gram89_right.bind (run row29424Orientation.signs 9 0x403242312130321021303120321032402140)) = box29424_15_gram95_run0 := by decide +kernel

private theorem box29424_15_gram95_run : box29424_15_gram89_right.bind (run row29424Orientation.signs 9 0x403242312130321021303120321032402140) = box29424_15_gram95_run0 :=
  box29424_15_gram95_run0_eq

def box29424_15_gram95 : Tree 12 := .close 9 0x403242312130321021303120321032402140
private theorem box29424_15_gram95_checked : box29424_15_gram95.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram89_right = true :=
  Tree.checkToFrom_close_eq box29424_15_gram95_run (by decide +kernel)

def box29424_15_gram89 : Tree 12 := .split 25 0x423032109761973196217340714021303210617476427042913292814230213032103240214081302130a082328083408420 2 4 (-93465920325677) box29424_15_gram90 box29424_15_gram95
private theorem box29424_15_gram89_checked : box29424_15_gram89.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram88_left = true :=
  Tree.checkToFrom_split_eq box29424_15_gram89_run box29424_15_gram89_left_eq box29424_15_gram89_right_eq box29424_15_gram90_checked box29424_15_gram95_checked

private def box29424_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram88_right.bind (run row29424Orientation.signs 32 0xa2846174708287427642913292814231714021308120321091329281213081203210a0827082873291322130321097402130832090329731942173403240714032107082928132418740214084308130213070823280874083408430831081408420))).map Grid.toRows)
private def box29424_15_gram96_run0 : Option (Grid 12) := box29424_15_gram96_run0Rows.map Grid.ofRows
private theorem box29424_15_gram96_run0_eq : (box29424_15_gram88_right.bind (run row29424Orientation.signs 32 0xa2846174708287427642913292814231714021308120321091329281213081203210a0827082873291322130321097402130832090329731942173403240714032107082928132418740214084308130213070823280874083408430831081408420)) = box29424_15_gram96_run0 := by decide +kernel

private def box29424_15_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram96_run0.bind (run row29424Orientation.signs 17 0xa2846174708287427642913292814231714021308120321091329281213081203210))).map Grid.toRows)
private def box29424_15_gram96_run32 : Option (Grid 12) := box29424_15_gram96_run32Rows.map Grid.ofRows
private theorem box29424_15_gram96_run32_eq : (box29424_15_gram96_run0.bind (run row29424Orientation.signs 17 0xa2846174708287427642913292814231714021308120321091329281213081203210)) = box29424_15_gram96_run32 := by decide +kernel

private theorem box29424_15_gram96_run : box29424_15_gram88_right.bind (run row29424Orientation.signs 49 0xa2846174708287427642913292814231714021308120321091329281213081203210a0827082873291322130321097402130832090329731942173403240714032107082928132418740214084308130213070823280874083408430831081408420) = box29424_15_gram96_run32 :=
  run_from_eq row29424Orientation.signs 32 17 0xa2846174708287427642913292814231714021308120321091329281213081203210a0827082873291322130321097402130832090329731942173403240714032107082928132418740214084308130213070823280874083408430831081408420 box29424_15_gram96_run0_eq (box29424_15_gram96_run32_eq)

private def box29424_15_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram96_run32 0 0 2 4 (-93465899242009) false).map Grid.toRows)
private def box29424_15_gram96_left : Option (Grid 12) := box29424_15_gram96_leftRows.map Grid.ofRows
private theorem box29424_15_gram96_left_eq : splitChild? row29424Orientation.signs box29424_15_gram96_run32 0 0 2 4 (-93465899242009) false = box29424_15_gram96_left := by decide +kernel

private def box29424_15_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram96_run32 0 0 2 4 (-93465899242009) true).map Grid.toRows)
private def box29424_15_gram96_right : Option (Grid 12) := box29424_15_gram96_rightRows.map Grid.ofRows
private theorem box29424_15_gram96_right_eq : splitChild? row29424Orientation.signs box29424_15_gram96_run32 0 0 2 4 (-93465899242009) true = box29424_15_gram96_right := by decide +kernel

private def box29424_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram96_left.bind (run row29424Orientation.signs 32 0x91b6b1a5a16565b3ba73b763b392b291b261a6515321a670a370a398a186a086b1a5ba73b7635261a651a970a670a37065b9b397a186a086b763a6519521a67065b9b397a186a086b7635261a6519521a67065b9a398b397a186a086b7635261a6519521a67065b9b397b196a186a086b76390435261a65195219421a67065b9a198b397a086b763526196219521a970a67065b9a098b397b76390439732913292815261962195219421a97065b9a098b3979132928152619621952165b9b763973291329281526196218621952163216021a97065b9a098b396617490439732913292815261962195219421632173407140812032106174a672764270426042913292815261523160217140214081203210))).map Grid.toRows)
private def box29424_15_gram97_run0 : Option (Grid 12) := box29424_15_gram97_run0Rows.map Grid.ofRows
private theorem box29424_15_gram97_run0_eq : (box29424_15_gram96_left.bind (run row29424Orientation.signs 32 0x91b6b1a5a16565b3ba73b763b392b291b261a6515321a670a370a398a186a086b1a5ba73b7635261a651a970a670a37065b9b397a186a086b763a6519521a67065b9b397a186a086b7635261a6519521a67065b9a398b397a186a086b7635261a6519521a67065b9b397b196a186a086b76390435261a65195219421a67065b9a198b397a086b763526196219521a970a67065b9a098b397b76390439732913292815261962195219421a97065b9a098b3979132928152619621952165b9b763973291329281526196218621952163216021a97065b9a098b396617490439732913292815261962195219421632173407140812032106174a672764270426042913292815261523160217140214081203210)) = box29424_15_gram97_run0 := by decide +kernel

private def box29424_15_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram97_run0.bind (run row29424Orientation.signs 32 0x91b6b1a5a16565b3ba73b763b392b291b261a6515321a670a370a398a186a086b1a5ba73b7635261a651a970a670a37065b9b397a186a086b763a6519521a67065b9b397a186a086b7635261a6519521a67065b9a398b397a186a086b7635261a6519521a67065b9b397b196a186a086b76390435261a65195219421a67065b9a198b397a086b763526196219521a970a67065b9a098b397b76390439732913292815261962195219421a97065b9a098b3979132928152619621952165b9b763973291329281526196218621952163216021))).map Grid.toRows)
private def box29424_15_gram97_run32 : Option (Grid 12) := box29424_15_gram97_run32Rows.map Grid.ofRows
private theorem box29424_15_gram97_run32_eq : (box29424_15_gram97_run0.bind (run row29424Orientation.signs 32 0x91b6b1a5a16565b3ba73b763b392b291b261a6515321a670a370a398a186a086b1a5ba73b7635261a651a970a670a37065b9b397a186a086b763a6519521a67065b9b397a186a086b7635261a6519521a67065b9a398b397a186a086b7635261a6519521a67065b9b397b196a186a086b76390435261a65195219421a67065b9a198b397a086b763526196219521a970a67065b9a098b397b76390439732913292815261962195219421a97065b9a098b3979132928152619621952165b9b763973291329281526196218621952163216021)) = box29424_15_gram97_run32 := by decide +kernel

private def box29424_15_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram97_run32.bind (run row29424Orientation.signs 32 0x91b6b1a5a16565b3ba73b763b392b291b261a6515321a670a370a398a186a086b1a5ba73b7635261a651a970a670a37065b9b397a186a086b763a6519521a67065b9b397a186a086b7635261a6519521a67065b9a398b397a186a086b7635261a6519521a67065b9b397b196a186a086b76390435261a65195219421a67065b9a198b397a086b763526196219521a970a670))).map Grid.toRows)
private def box29424_15_gram97_run64 : Option (Grid 12) := box29424_15_gram97_run64Rows.map Grid.ofRows
private theorem box29424_15_gram97_run64_eq : (box29424_15_gram97_run32.bind (run row29424Orientation.signs 32 0x91b6b1a5a16565b3ba73b763b392b291b261a6515321a670a370a398a186a086b1a5ba73b7635261a651a970a670a37065b9b397a186a086b763a6519521a67065b9b397a186a086b7635261a6519521a67065b9a398b397a186a086b7635261a6519521a67065b9b397b196a186a086b76390435261a65195219421a67065b9a198b397a086b763526196219521a970a670)) = box29424_15_gram97_run64 := by decide +kernel

private def box29424_15_gram97_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram97_run64.bind (run row29424Orientation.signs 32 0x91b6b1a5a16565b3ba73b763b392b291b261a6515321a670a370a398a186a086b1a5ba73b7635261a651a970a670a37065b9b397a186a086b763a6519521a67065b9b397a186a086b7635261a6519521a670))).map Grid.toRows)
private def box29424_15_gram97_run96 : Option (Grid 12) := box29424_15_gram97_run96Rows.map Grid.ofRows
private theorem box29424_15_gram97_run96_eq : (box29424_15_gram97_run64.bind (run row29424Orientation.signs 32 0x91b6b1a5a16565b3ba73b763b392b291b261a6515321a670a370a398a186a086b1a5ba73b7635261a651a970a670a37065b9b397a186a086b763a6519521a67065b9b397a186a086b7635261a6519521a670)) = box29424_15_gram97_run96 := by decide +kernel

private def box29424_15_gram97_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram97_run96.bind (run row29424Orientation.signs 9 0x91b6b1a5a16565b3ba73b763b392b291b261))).map Grid.toRows)
private def box29424_15_gram97_run128 : Option (Grid 12) := box29424_15_gram97_run128Rows.map Grid.ofRows
private theorem box29424_15_gram97_run128_eq : (box29424_15_gram97_run96.bind (run row29424Orientation.signs 9 0x91b6b1a5a16565b3ba73b763b392b291b261)) = box29424_15_gram97_run128 := by decide +kernel

private theorem box29424_15_gram97_run : box29424_15_gram96_left.bind (run row29424Orientation.signs 137 0x91b6b1a5a16565b3ba73b763b392b291b261a6515321a670a370a398a186a086b1a5ba73b7635261a651a970a670a37065b9b397a186a086b763a6519521a67065b9b397a186a086b7635261a6519521a67065b9a398b397a186a086b7635261a6519521a67065b9b397b196a186a086b76390435261a65195219421a67065b9a198b397a086b763526196219521a970a67065b9a098b397b76390439732913292815261962195219421a97065b9a098b3979132928152619621952165b9b763973291329281526196218621952163216021a97065b9a098b396617490439732913292815261962195219421632173407140812032106174a672764270426042913292815261523160217140214081203210) = box29424_15_gram97_run128 :=
  run_from_eq row29424Orientation.signs 32 105 0x91b6b1a5a16565b3ba73b763b392b291b261a6515321a670a370a398a186a086b1a5ba73b7635261a651a970a670a37065b9b397a186a086b763a6519521a67065b9b397a186a086b7635261a6519521a67065b9a398b397a186a086b7635261a6519521a67065b9b397b196a186a086b76390435261a65195219421a67065b9a198b397a086b763526196219521a970a67065b9a098b397b76390439732913292815261962195219421a97065b9a098b3979132928152619621952165b9b763973291329281526196218621952163216021a97065b9a098b396617490439732913292815261962195219421632173407140812032106174a672764270426042913292815261523160217140214081203210 box29424_15_gram97_run0_eq (run_from_eq row29424Orientation.signs 32 73 0x91b6b1a5a16565b3ba73b763b392b291b261a6515321a670a370a398a186a086b1a5ba73b7635261a651a970a670a37065b9b397a186a086b763a6519521a67065b9b397a186a086b7635261a6519521a67065b9a398b397a186a086b7635261a6519521a67065b9b397b196a186a086b76390435261a65195219421a67065b9a198b397a086b763526196219521a970a67065b9a098b397b76390439732913292815261962195219421a97065b9a098b3979132928152619621952165b9b763973291329281526196218621952163216021 box29424_15_gram97_run32_eq (run_from_eq row29424Orientation.signs 32 41 0x91b6b1a5a16565b3ba73b763b392b291b261a6515321a670a370a398a186a086b1a5ba73b7635261a651a970a670a37065b9b397a186a086b763a6519521a67065b9b397a186a086b7635261a6519521a67065b9a398b397a186a086b7635261a6519521a67065b9b397b196a186a086b76390435261a65195219421a67065b9a198b397a086b763526196219521a970a670 box29424_15_gram97_run64_eq (run_from_eq row29424Orientation.signs 32 9 0x91b6b1a5a16565b3ba73b763b392b291b261a6515321a670a370a398a186a086b1a5ba73b7635261a651a970a670a37065b9b397a186a086b763a6519521a67065b9b397a186a086b7635261a6519521a670 box29424_15_gram97_run96_eq (box29424_15_gram97_run128_eq))))

private def box29424_15_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram97_run128 0 0 0 8 (161895790387559) false).map Grid.toRows)
private def box29424_15_gram97_left : Option (Grid 12) := box29424_15_gram97_leftRows.map Grid.ofRows
private theorem box29424_15_gram97_left_eq : splitChild? row29424Orientation.signs box29424_15_gram97_run128 0 0 0 8 (161895790387559) false = box29424_15_gram97_left := by decide +kernel

private def box29424_15_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram97_run128 0 0 0 8 (161895790387559) true).map Grid.toRows)
private def box29424_15_gram97_right : Option (Grid 12) := box29424_15_gram97_rightRows.map Grid.ofRows
private theorem box29424_15_gram97_right_eq : splitChild? row29424Orientation.signs box29424_15_gram97_run128 0 0 0 8 (161895790387559) true = box29424_15_gram97_right := by decide +kernel

private def box29424_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram97_left.bind (run row29424Orientation.signs 1 0x9231))).map Grid.toRows)
private def box29424_15_gram98_run0 : Option (Grid 12) := box29424_15_gram98_run0Rows.map Grid.ofRows
private theorem box29424_15_gram98_run0_eq : (box29424_15_gram97_left.bind (run row29424Orientation.signs 1 0x9231)) = box29424_15_gram98_run0 := by decide +kernel

private theorem box29424_15_gram98_run : box29424_15_gram97_left.bind (run row29424Orientation.signs 1 0x9231) = box29424_15_gram98_run0 :=
  box29424_15_gram98_run0_eq

def box29424_15_gram98 : Tree 12 := .close 1 0x9231
private theorem box29424_15_gram98_checked : box29424_15_gram98.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram97_left = true :=
  Tree.checkToFrom_close_eq box29424_15_gram98_run (by decide +kernel)

private def box29424_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram97_right.bind (run row29424Orientation.signs 1 0x9231))).map Grid.toRows)
private def box29424_15_gram99_run0 : Option (Grid 12) := box29424_15_gram99_run0Rows.map Grid.ofRows
private theorem box29424_15_gram99_run0_eq : (box29424_15_gram97_right.bind (run row29424Orientation.signs 1 0x9231)) = box29424_15_gram99_run0 := by decide +kernel

private theorem box29424_15_gram99_run : box29424_15_gram97_right.bind (run row29424Orientation.signs 1 0x9231) = box29424_15_gram99_run0 :=
  box29424_15_gram99_run0_eq

def box29424_15_gram99 : Tree 12 := .close 1 0x9231
private theorem box29424_15_gram99_checked : box29424_15_gram99.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram97_right = true :=
  Tree.checkToFrom_close_eq box29424_15_gram99_run (by decide +kernel)

def box29424_15_gram97 : Tree 12 := .split 137 0x91b6b1a5a16565b3ba73b763b392b291b261a6515321a670a370a398a186a086b1a5ba73b7635261a651a970a670a37065b9b397a186a086b763a6519521a67065b9b397a186a086b7635261a6519521a67065b9a398b397a186a086b7635261a6519521a67065b9b397b196a186a086b76390435261a65195219421a67065b9a198b397a086b763526196219521a970a67065b9a098b397b76390439732913292815261962195219421a97065b9a098b3979132928152619621952165b9b763973291329281526196218621952163216021a97065b9a098b396617490439732913292815261962195219421632173407140812032106174a672764270426042913292815261523160217140214081203210 0 8 (161895790387559) box29424_15_gram98 box29424_15_gram99
private theorem box29424_15_gram97_checked : box29424_15_gram97.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram96_left = true :=
  Tree.checkToFrom_split_eq box29424_15_gram97_run box29424_15_gram97_left_eq box29424_15_gram97_right_eq box29424_15_gram98_checked box29424_15_gram99_checked

private def box29424_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram96_right.bind (run row29424Orientation.signs 8 0x40324230321021303120321032402140))).map Grid.toRows)
private def box29424_15_gram100_run0 : Option (Grid 12) := box29424_15_gram100_run0Rows.map Grid.ofRows
private theorem box29424_15_gram100_run0_eq : (box29424_15_gram96_right.bind (run row29424Orientation.signs 8 0x40324230321021303120321032402140)) = box29424_15_gram100_run0 := by decide +kernel

private theorem box29424_15_gram100_run : box29424_15_gram96_right.bind (run row29424Orientation.signs 8 0x40324230321021303120321032402140) = box29424_15_gram100_run0 :=
  box29424_15_gram100_run0_eq

def box29424_15_gram100 : Tree 12 := .close 8 0x40324230321021303120321032402140
private theorem box29424_15_gram100_checked : box29424_15_gram100.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram96_right = true :=
  Tree.checkToFrom_close_eq box29424_15_gram100_run (by decide +kernel)

def box29424_15_gram96 : Tree 12 := .split 49 0xa2846174708287427642913292814231714021308120321091329281213081203210a0827082873291322130321097402130832090329731942173403240714032107082928132418740214084308130213070823280874083408430831081408420 2 4 (-93465899242009) box29424_15_gram97 box29424_15_gram100
private theorem box29424_15_gram96_checked : box29424_15_gram96.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram88_right = true :=
  Tree.checkToFrom_split_eq box29424_15_gram96_run box29424_15_gram96_left_eq box29424_15_gram96_right_eq box29424_15_gram97_checked box29424_15_gram100_checked

def box29424_15_gram88 : Tree 12 := .split 2 0x83418420 0 8 (152335176935183) box29424_15_gram89 box29424_15_gram96
private theorem box29424_15_gram88_checked : box29424_15_gram88.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram87_left = true :=
  Tree.checkToFrom_split_eq box29424_15_gram88_run box29424_15_gram88_left_eq box29424_15_gram88_right_eq box29424_15_gram89_checked box29424_15_gram96_checked

private def box29424_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram87_right.bind (run row29424Orientation.signs 1 0x7642))).map Grid.toRows)
private def box29424_15_gram101_run0 : Option (Grid 12) := box29424_15_gram101_run0Rows.map Grid.ofRows
private theorem box29424_15_gram101_run0_eq : (box29424_15_gram87_right.bind (run row29424Orientation.signs 1 0x7642)) = box29424_15_gram101_run0 := by decide +kernel

private theorem box29424_15_gram101_run : box29424_15_gram87_right.bind (run row29424Orientation.signs 1 0x7642) = box29424_15_gram101_run0 :=
  box29424_15_gram101_run0_eq

def box29424_15_gram101 : Tree 12 := .close 1 0x7642
private theorem box29424_15_gram101_checked : box29424_15_gram101.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram87_right = true :=
  Tree.checkToFrom_close_eq box29424_15_gram101_run (by decide +kernel)

def box29424_15_gram87 : Tree 12 := .split 3 0x814081308420 2 4 (-66452756886236) box29424_15_gram88 box29424_15_gram101
private theorem box29424_15_gram87_checked : box29424_15_gram87.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram86_left = true :=
  Tree.checkToFrom_split_eq box29424_15_gram87_run box29424_15_gram87_left_eq box29424_15_gram87_right_eq box29424_15_gram88_checked box29424_15_gram101_checked

private theorem box29424_15_gram102_run : box29424_15_gram86_right.bind (run row29424Orientation.signs 0 0x0) = box29424_15_gram86_right :=
  run_from_zero row29424Orientation.signs 0 box29424_15_gram86_right

private def box29424_15_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram86_right 0 0 2 4 (-66452756886236) false).map Grid.toRows)
private def box29424_15_gram102_left : Option (Grid 12) := box29424_15_gram102_leftRows.map Grid.ofRows
private theorem box29424_15_gram102_left_eq : splitChild? row29424Orientation.signs box29424_15_gram86_right 0 0 2 4 (-66452756886236) false = box29424_15_gram102_left := by decide +kernel

private def box29424_15_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram86_right 0 0 2 4 (-66452756886236) true).map Grid.toRows)
private def box29424_15_gram102_right : Option (Grid 12) := box29424_15_gram102_rightRows.map Grid.ofRows
private theorem box29424_15_gram102_right_eq : splitChild? row29424Orientation.signs box29424_15_gram86_right 0 0 2 4 (-66452756886236) true = box29424_15_gram102_right := by decide +kernel

private def box29424_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram102_left.bind (run row29424Orientation.signs 4 0x7340607476427042))).map Grid.toRows)
private def box29424_15_gram103_run0 : Option (Grid 12) := box29424_15_gram103_run0Rows.map Grid.ofRows
private theorem box29424_15_gram103_run0_eq : (box29424_15_gram102_left.bind (run row29424Orientation.signs 4 0x7340607476427042)) = box29424_15_gram103_run0 := by decide +kernel

private theorem box29424_15_gram103_run : box29424_15_gram102_left.bind (run row29424Orientation.signs 4 0x7340607476427042) = box29424_15_gram103_run0 :=
  box29424_15_gram103_run0_eq

private def box29424_15_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram103_run0 0 0 0 8 (190577630744687) false).map Grid.toRows)
private def box29424_15_gram103_left : Option (Grid 12) := box29424_15_gram103_leftRows.map Grid.ofRows
private theorem box29424_15_gram103_left_eq : splitChild? row29424Orientation.signs box29424_15_gram103_run0 0 0 0 8 (190577630744687) false = box29424_15_gram103_left := by decide +kernel

private def box29424_15_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram103_run0 0 0 0 8 (190577630744687) true).map Grid.toRows)
private def box29424_15_gram103_right : Option (Grid 12) := box29424_15_gram103_rightRows.map Grid.ofRows
private theorem box29424_15_gram103_right_eq : splitChild? row29424Orientation.signs box29424_15_gram103_run0 0 0 0 8 (190577630744687) true = box29424_15_gram103_right := by decide +kernel

private def box29424_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram103_left.bind (run row29424Orientation.signs 32 0x65b9a398b3966174a0737082874276428732913292814231962195216321a9707340714021303210a398a0986174904390827082874276429732873291329281526142319421a9707340714021303210a09870829732873291329281a9707340213032109043708287429732873242319421213032109132928152817340213032109740943042308130213083203210a0986174904390827082b76297819481928187403240714021408430813021303298a082708232808740834084308310a2848341814081308420))).map Grid.toRows)
private def box29424_15_gram104_run0 : Option (Grid 12) := box29424_15_gram104_run0Rows.map Grid.ofRows
private theorem box29424_15_gram104_run0_eq : (box29424_15_gram103_left.bind (run row29424Orientation.signs 32 0x65b9a398b3966174a0737082874276428732913292814231962195216321a9707340714021303210a398a0986174904390827082874276429732873291329281526142319421a9707340714021303210a09870829732873291329281a9707340213032109043708287429732873242319421213032109132928152817340213032109740943042308130213083203210a0986174904390827082b76297819481928187403240714021408430813021303298a082708232808740834084308310a2848341814081308420)) = box29424_15_gram104_run0 := by decide +kernel

private def box29424_15_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram104_run0.bind (run row29424Orientation.signs 32 0x65b9a398b3966174a0737082874276428732913292814231962195216321a9707340714021303210a398a0986174904390827082874276429732873291329281526142319421a9707340714021303210a09870829732873291329281a9707340213032109043708287429732873242319421213032109132928152817340213032109740943042308130))).map Grid.toRows)
private def box29424_15_gram104_run32 : Option (Grid 12) := box29424_15_gram104_run32Rows.map Grid.ofRows
private theorem box29424_15_gram104_run32_eq : (box29424_15_gram104_run0.bind (run row29424Orientation.signs 32 0x65b9a398b3966174a0737082874276428732913292814231962195216321a9707340714021303210a398a0986174904390827082874276429732873291329281526142319421a9707340714021303210a09870829732873291329281a9707340213032109043708287429732873242319421213032109132928152817340213032109740943042308130)) = box29424_15_gram104_run32 := by decide +kernel

private def box29424_15_gram104_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram104_run32.bind (run row29424Orientation.signs 32 0x65b9a398b3966174a0737082874276428732913292814231962195216321a9707340714021303210a398a0986174904390827082874276429732873291329281526142319421a9707340))).map Grid.toRows)
private def box29424_15_gram104_run64 : Option (Grid 12) := box29424_15_gram104_run64Rows.map Grid.ofRows
private theorem box29424_15_gram104_run64_eq : (box29424_15_gram104_run32.bind (run row29424Orientation.signs 32 0x65b9a398b3966174a0737082874276428732913292814231962195216321a9707340714021303210a398a0986174904390827082874276429732873291329281526142319421a9707340)) = box29424_15_gram104_run64 := by decide +kernel

private def box29424_15_gram104_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram104_run64.bind (run row29424Orientation.signs 5 0x65b9a398b3966174a073))).map Grid.toRows)
private def box29424_15_gram104_run96 : Option (Grid 12) := box29424_15_gram104_run96Rows.map Grid.ofRows
private theorem box29424_15_gram104_run96_eq : (box29424_15_gram104_run64.bind (run row29424Orientation.signs 5 0x65b9a398b3966174a073)) = box29424_15_gram104_run96 := by decide +kernel

private theorem box29424_15_gram104_run : box29424_15_gram103_left.bind (run row29424Orientation.signs 101 0x65b9a398b3966174a0737082874276428732913292814231962195216321a9707340714021303210a398a0986174904390827082874276429732873291329281526142319421a9707340714021303210a09870829732873291329281a9707340213032109043708287429732873242319421213032109132928152817340213032109740943042308130213083203210a0986174904390827082b76297819481928187403240714021408430813021303298a082708232808740834084308310a2848341814081308420) = box29424_15_gram104_run96 :=
  run_from_eq row29424Orientation.signs 32 69 0x65b9a398b3966174a0737082874276428732913292814231962195216321a9707340714021303210a398a0986174904390827082874276429732873291329281526142319421a9707340714021303210a09870829732873291329281a9707340213032109043708287429732873242319421213032109132928152817340213032109740943042308130213083203210a0986174904390827082b76297819481928187403240714021408430813021303298a082708232808740834084308310a2848341814081308420 box29424_15_gram104_run0_eq (run_from_eq row29424Orientation.signs 32 37 0x65b9a398b3966174a0737082874276428732913292814231962195216321a9707340714021303210a398a0986174904390827082874276429732873291329281526142319421a9707340714021303210a09870829732873291329281a9707340213032109043708287429732873242319421213032109132928152817340213032109740943042308130 box29424_15_gram104_run32_eq (run_from_eq row29424Orientation.signs 32 5 0x65b9a398b3966174a0737082874276428732913292814231962195216321a9707340714021303210a398a0986174904390827082874276429732873291329281526142319421a9707340 box29424_15_gram104_run64_eq (box29424_15_gram104_run96_eq)))

private def box29424_15_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram104_run96 0 0 2 4 (-93465917136907) false).map Grid.toRows)
private def box29424_15_gram104_left : Option (Grid 12) := box29424_15_gram104_leftRows.map Grid.ofRows
private theorem box29424_15_gram104_left_eq : splitChild? row29424Orientation.signs box29424_15_gram104_run96 0 0 2 4 (-93465917136907) false = box29424_15_gram104_left := by decide +kernel

private def box29424_15_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram104_run96 0 0 2 4 (-93465917136907) true).map Grid.toRows)
private def box29424_15_gram104_right : Option (Grid 12) := box29424_15_gram104_rightRows.map Grid.ofRows
private theorem box29424_15_gram104_right_eq : splitChild? row29424Orientation.signs box29424_15_gram104_run96 0 0 2 4 (-93465917136907) true = box29424_15_gram104_right := by decide +kernel

private def box29424_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram104_left.bind (run row29424Orientation.signs 32 0xb17575b3b7a375a3ba73ba53b753b392b192b7627532913252b1b2919281a361b261a651b321532165b952b991b6a1b5b1a5ba73a6735273b763b753b392b1929132b29192817561b261a6519621952165b9a398a198b196b1a575a3ba73b7637563913292815261962195216321a97065b9a398a198b397a08461748493b7639043908297329132928152619621952194216321a970a47073407140321065b9b397a08461748493a073b76390437642714270429732913292815261962194216321a4707340714021403210))).map Grid.toRows)
private def box29424_15_gram105_run0 : Option (Grid 12) := box29424_15_gram105_run0Rows.map Grid.ofRows
private theorem box29424_15_gram105_run0_eq : (box29424_15_gram104_left.bind (run row29424Orientation.signs 32 0xb17575b3b7a375a3ba73ba53b753b392b192b7627532913252b1b2919281a361b261a651b321532165b952b991b6a1b5b1a5ba73a6735273b763b753b392b1929132b29192817561b261a6519621952165b9a398a198b196b1a575a3ba73b7637563913292815261962195216321a97065b9a398a198b397a08461748493b7639043908297329132928152619621952194216321a970a47073407140321065b9b397a08461748493a073b76390437642714270429732913292815261962194216321a4707340714021403210)) = box29424_15_gram105_run0 := by decide +kernel

private def box29424_15_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram105_run0.bind (run row29424Orientation.signs 32 0xb17575b3b7a375a3ba73ba53b753b392b192b7627532913252b1b2919281a361b261a651b321532165b952b991b6a1b5b1a5ba73a6735273b763b753b392b1929132b29192817561b261a6519621952165b9a398a198b196b1a575a3ba73b7637563913292815261962195216321a97065b9a398a198b397a08461748493b763904390829732913292815261))).map Grid.toRows)
private def box29424_15_gram105_run32 : Option (Grid 12) := box29424_15_gram105_run32Rows.map Grid.ofRows
private theorem box29424_15_gram105_run32_eq : (box29424_15_gram105_run0.bind (run row29424Orientation.signs 32 0xb17575b3b7a375a3ba73ba53b753b392b192b7627532913252b1b2919281a361b261a651b321532165b952b991b6a1b5b1a5ba73a6735273b763b753b392b1929132b29192817561b261a6519621952165b9a398a198b196b1a575a3ba73b7637563913292815261962195216321a97065b9a398a198b397a08461748493b763904390829732913292815261)) = box29424_15_gram105_run32 := by decide +kernel

private def box29424_15_gram105_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram105_run32.bind (run row29424Orientation.signs 32 0xb17575b3b7a375a3ba73ba53b753b392b192b7627532913252b1b2919281a361b261a651b321532165b952b991b6a1b5b1a5ba73a6735273b763b753b392b1929132b29192817561b261a651))).map Grid.toRows)
private def box29424_15_gram105_run64 : Option (Grid 12) := box29424_15_gram105_run64Rows.map Grid.ofRows
private theorem box29424_15_gram105_run64_eq : (box29424_15_gram105_run32.bind (run row29424Orientation.signs 32 0xb17575b3b7a375a3ba73ba53b753b392b192b7627532913252b1b2919281a361b261a651b321532165b952b991b6a1b5b1a5ba73a6735273b763b753b392b1929132b29192817561b261a651)) = box29424_15_gram105_run64 := by decide +kernel

private def box29424_15_gram105_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram105_run64.bind (run row29424Orientation.signs 6 0xb17575b3b7a375a3ba73ba53))).map Grid.toRows)
private def box29424_15_gram105_run96 : Option (Grid 12) := box29424_15_gram105_run96Rows.map Grid.ofRows
private theorem box29424_15_gram105_run96_eq : (box29424_15_gram105_run64.bind (run row29424Orientation.signs 6 0xb17575b3b7a375a3ba73ba53)) = box29424_15_gram105_run96 := by decide +kernel

private theorem box29424_15_gram105_run : box29424_15_gram104_left.bind (run row29424Orientation.signs 102 0xb17575b3b7a375a3ba73ba53b753b392b192b7627532913252b1b2919281a361b261a651b321532165b952b991b6a1b5b1a5ba73a6735273b763b753b392b1929132b29192817561b261a6519621952165b9a398a198b196b1a575a3ba73b7637563913292815261962195216321a97065b9a398a198b397a08461748493b7639043908297329132928152619621952194216321a970a47073407140321065b9b397a08461748493a073b76390437642714270429732913292815261962194216321a4707340714021403210) = box29424_15_gram105_run96 :=
  run_from_eq row29424Orientation.signs 32 70 0xb17575b3b7a375a3ba73ba53b753b392b192b7627532913252b1b2919281a361b261a651b321532165b952b991b6a1b5b1a5ba73a6735273b763b753b392b1929132b29192817561b261a6519621952165b9a398a198b196b1a575a3ba73b7637563913292815261962195216321a97065b9a398a198b397a08461748493b7639043908297329132928152619621952194216321a970a47073407140321065b9b397a08461748493a073b76390437642714270429732913292815261962194216321a4707340714021403210 box29424_15_gram105_run0_eq (run_from_eq row29424Orientation.signs 32 38 0xb17575b3b7a375a3ba73ba53b753b392b192b7627532913252b1b2919281a361b261a651b321532165b952b991b6a1b5b1a5ba73a6735273b763b753b392b1929132b29192817561b261a6519621952165b9a398a198b196b1a575a3ba73b7637563913292815261962195216321a97065b9a398a198b397a08461748493b763904390829732913292815261 box29424_15_gram105_run32_eq (run_from_eq row29424Orientation.signs 32 6 0xb17575b3b7a375a3ba73ba53b753b392b192b7627532913252b1b2919281a361b261a651b321532165b952b991b6a1b5b1a5ba73a6735273b763b753b392b1929132b29192817561b261a651 box29424_15_gram105_run64_eq (box29424_15_gram105_run96_eq)))

def box29424_15_gram105 : Tree 12 := .close 102 0xb17575b3b7a375a3ba73ba53b753b392b192b7627532913252b1b2919281a361b261a651b321532165b952b991b6a1b5b1a5ba73a6735273b763b753b392b1929132b29192817561b261a6519621952165b9a398a198b196b1a575a3ba73b7637563913292815261962195216321a97065b9a398a198b397a08461748493b7639043908297329132928152619621952194216321a970a47073407140321065b9b397a08461748493a073b76390437642714270429732913292815261962194216321a4707340714021403210
private theorem box29424_15_gram105_checked : box29424_15_gram105.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram104_left = true :=
  Tree.checkToFrom_close_eq box29424_15_gram105_run (by decide +kernel)

private def box29424_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram104_right.bind (run row29424Orientation.signs 31 0x91b6b1a56174ba73b763764263429132968192814231862173407140213031203210a398a198b39670828742873291328132632183403240814021408420))).map Grid.toRows)
private def box29424_15_gram106_run0 : Option (Grid 12) := box29424_15_gram106_run0Rows.map Grid.ofRows
private theorem box29424_15_gram106_run0_eq : (box29424_15_gram104_right.bind (run row29424Orientation.signs 31 0x91b6b1a56174ba73b763764263429132968192814231862173407140213031203210a398a198b39670828742873291328132632183403240814021408420)) = box29424_15_gram106_run0 := by decide +kernel

private theorem box29424_15_gram106_run : box29424_15_gram104_right.bind (run row29424Orientation.signs 31 0x91b6b1a56174ba73b763764263429132968192814231862173407140213031203210a398a198b39670828742873291328132632183403240814021408420) = box29424_15_gram106_run0 :=
  box29424_15_gram106_run0_eq

def box29424_15_gram106 : Tree 12 := .close 31 0x91b6b1a56174ba73b763764263429132968192814231862173407140213031203210a398a198b39670828742873291328132632183403240814021408420
private theorem box29424_15_gram106_checked : box29424_15_gram106.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram104_right = true :=
  Tree.checkToFrom_close_eq box29424_15_gram106_run (by decide +kernel)

def box29424_15_gram104 : Tree 12 := .split 101 0x65b9a398b3966174a0737082874276428732913292814231962195216321a9707340714021303210a398a0986174904390827082874276429732873291329281526142319421a9707340714021303210a09870829732873291329281a9707340213032109043708287429732873242319421213032109132928152817340213032109740943042308130213083203210a0986174904390827082b76297819481928187403240714021408430813021303298a082708232808740834084308310a2848341814081308420 2 4 (-93465917136907) box29424_15_gram105 box29424_15_gram106
private theorem box29424_15_gram104_checked : box29424_15_gram104.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram103_left = true :=
  Tree.checkToFrom_split_eq box29424_15_gram104_run box29424_15_gram104_left_eq box29424_15_gram104_right_eq box29424_15_gram105_checked box29424_15_gram106_checked

private def box29424_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram103_right.bind (run row29424Orientation.signs 3 0x873081308320))).map Grid.toRows)
private def box29424_15_gram107_run0 : Option (Grid 12) := box29424_15_gram107_run0Rows.map Grid.ofRows
private theorem box29424_15_gram107_run0_eq : (box29424_15_gram103_right.bind (run row29424Orientation.signs 3 0x873081308320)) = box29424_15_gram107_run0 := by decide +kernel

private theorem box29424_15_gram107_run : box29424_15_gram103_right.bind (run row29424Orientation.signs 3 0x873081308320) = box29424_15_gram107_run0 :=
  box29424_15_gram107_run0_eq

private def box29424_15_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram107_run0 0 0 2 4 (-84740949352553) false).map Grid.toRows)
private def box29424_15_gram107_left : Option (Grid 12) := box29424_15_gram107_leftRows.map Grid.ofRows
private theorem box29424_15_gram107_left_eq : splitChild? row29424Orientation.signs box29424_15_gram107_run0 0 0 2 4 (-84740949352553) false = box29424_15_gram107_left := by decide +kernel

private def box29424_15_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram107_run0 0 0 2 4 (-84740949352553) true).map Grid.toRows)
private def box29424_15_gram107_right : Option (Grid 12) := box29424_15_gram107_rightRows.map Grid.ofRows
private theorem box29424_15_gram107_right_eq : splitChild? row29424Orientation.signs box29424_15_gram107_run0 0 0 2 4 (-84740949352553) true = box29424_15_gram107_right := by decide +kernel

private def box29424_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram107_left.bind (run row29424Orientation.signs 32 0x9821219092809180814092309130813084208320908484939483804390829281834032402140943032988143904390829481928190618341843121708140714084206174847270426042))).map Grid.toRows)
private def box29424_15_gram108_run0 : Option (Grid 12) := box29424_15_gram108_run0Rows.map Grid.ofRows
private theorem box29424_15_gram108_run0_eq : (box29424_15_gram107_left.bind (run row29424Orientation.signs 32 0x9821219092809180814092309130813084208320908484939483804390829281834032402140943032988143904390829481928190618341843121708140714084206174847270426042)) = box29424_15_gram108_run0 := by decide +kernel

private def box29424_15_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram108_run0.bind (run row29424Orientation.signs 5 0x98212190928091808140))).map Grid.toRows)
private def box29424_15_gram108_run32 : Option (Grid 12) := box29424_15_gram108_run32Rows.map Grid.ofRows
private theorem box29424_15_gram108_run32_eq : (box29424_15_gram108_run0.bind (run row29424Orientation.signs 5 0x98212190928091808140)) = box29424_15_gram108_run32 := by decide +kernel

private theorem box29424_15_gram108_run : box29424_15_gram107_left.bind (run row29424Orientation.signs 37 0x9821219092809180814092309130813084208320908484939483804390829281834032402140943032988143904390829481928190618341843121708140714084206174847270426042) = box29424_15_gram108_run32 :=
  run_from_eq row29424Orientation.signs 32 5 0x9821219092809180814092309130813084208320908484939483804390829281834032402140943032988143904390829481928190618341843121708140714084206174847270426042 box29424_15_gram108_run0_eq (box29424_15_gram108_run32_eq)

def box29424_15_gram108 : Tree 12 := .close 37 0x9821219092809180814092309130813084208320908484939483804390829281834032402140943032988143904390829481928190618341843121708140714084206174847270426042
private theorem box29424_15_gram108_checked : box29424_15_gram108.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram107_left = true :=
  Tree.checkToFrom_close_eq box29424_15_gram108_run (by decide +kernel)

private def box29424_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram107_right.bind (run row29424Orientation.signs 4 0x3180834081408420))).map Grid.toRows)
private def box29424_15_gram109_run0 : Option (Grid 12) := box29424_15_gram109_run0Rows.map Grid.ofRows
private theorem box29424_15_gram109_run0_eq : (box29424_15_gram107_right.bind (run row29424Orientation.signs 4 0x3180834081408420)) = box29424_15_gram109_run0 := by decide +kernel

private theorem box29424_15_gram109_run : box29424_15_gram107_right.bind (run row29424Orientation.signs 4 0x3180834081408420) = box29424_15_gram109_run0 :=
  box29424_15_gram109_run0_eq

def box29424_15_gram109 : Tree 12 := .close 4 0x3180834081408420
private theorem box29424_15_gram109_checked : box29424_15_gram109.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram107_right = true :=
  Tree.checkToFrom_close_eq box29424_15_gram109_run (by decide +kernel)

def box29424_15_gram107 : Tree 12 := .split 3 0x873081308320 2 4 (-84740949352553) box29424_15_gram108 box29424_15_gram109
private theorem box29424_15_gram107_checked : box29424_15_gram107.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram103_right = true :=
  Tree.checkToFrom_split_eq box29424_15_gram107_run box29424_15_gram107_left_eq box29424_15_gram107_right_eq box29424_15_gram108_checked box29424_15_gram109_checked

def box29424_15_gram103 : Tree 12 := .split 4 0x7340607476427042 0 8 (190577630744687) box29424_15_gram104 box29424_15_gram107
private theorem box29424_15_gram103_checked : box29424_15_gram103.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram102_left = true :=
  Tree.checkToFrom_split_eq box29424_15_gram103_run box29424_15_gram103_left_eq box29424_15_gram103_right_eq box29424_15_gram104_checked box29424_15_gram107_checked

private def box29424_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram102_right.bind (run row29424Orientation.signs 1 0x7642))).map Grid.toRows)
private def box29424_15_gram110_run0 : Option (Grid 12) := box29424_15_gram110_run0Rows.map Grid.ofRows
private theorem box29424_15_gram110_run0_eq : (box29424_15_gram102_right.bind (run row29424Orientation.signs 1 0x7642)) = box29424_15_gram110_run0 := by decide +kernel

private theorem box29424_15_gram110_run : box29424_15_gram102_right.bind (run row29424Orientation.signs 1 0x7642) = box29424_15_gram110_run0 :=
  box29424_15_gram110_run0_eq

def box29424_15_gram110 : Tree 12 := .close 1 0x7642
private theorem box29424_15_gram110_checked : box29424_15_gram110.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram102_right = true :=
  Tree.checkToFrom_close_eq box29424_15_gram110_run (by decide +kernel)

def box29424_15_gram102 : Tree 12 := .split 0 0x0 2 4 (-66452756886236) box29424_15_gram103 box29424_15_gram110
private theorem box29424_15_gram102_checked : box29424_15_gram102.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram86_right = true :=
  Tree.checkToFrom_split_eq box29424_15_gram102_run box29424_15_gram102_left_eq box29424_15_gram102_right_eq box29424_15_gram103_checked box29424_15_gram110_checked

def box29424_15_gram86 : Tree 12 := .split 1 0x8462 0 8 (171456403839935) box29424_15_gram87 box29424_15_gram102
theorem box29424_15_gram86_checked : box29424_15_gram86.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box29424_15_gram86_run box29424_15_gram86_left_eq box29424_15_gram86_right_eq box29424_15_gram87_checked box29424_15_gram102_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
