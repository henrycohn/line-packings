module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box11.Bounds

/-! # Gram checks for row 11986 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11986_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram23_left.bind (run row11986Orientation.signs 7 0xa37591a490a440a1a780a130a310))).map Grid.toRows)
private def box11986_11_gram24_run0 : Option (Grid 12) := box11986_11_gram24_run0Rows.map Grid.ofRows
private theorem box11986_11_gram24_run0_eq : (box11986_11_gram23_left.bind (run row11986Orientation.signs 7 0xa37591a490a440a1a780a130a310)) = box11986_11_gram24_run0 := by decide +kernel

private theorem box11986_11_gram24_run : box11986_11_gram23_left.bind (run row11986Orientation.signs 7 0xa37591a490a440a1a780a130a310) = box11986_11_gram24_run0 :=
  box11986_11_gram24_run0_eq

private def box11986_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram24_run0 0 0 0 5 (136948164337796) false).map Grid.toRows)
private def box11986_11_gram24_left : Option (Grid 12) := box11986_11_gram24_leftRows.map Grid.ofRows
private theorem box11986_11_gram24_left_eq : splitChild? row11986Orientation.signs box11986_11_gram24_run0 0 0 0 5 (136948164337796) false = box11986_11_gram24_left := by decide +kernel

private def box11986_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram24_run0 0 0 0 5 (136948164337796) true).map Grid.toRows)
private def box11986_11_gram24_right : Option (Grid 12) := box11986_11_gram24_rightRows.map Grid.ofRows
private theorem box11986_11_gram24_right_eq : splitChild? row11986Orientation.signs box11986_11_gram24_run0 0 0 0 5 (136948164337796) true = box11986_11_gram24_right := by decide +kernel

private def box11986_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram24_left.bind (run row11986Orientation.signs 5 0x90719172217082a0a250))).map Grid.toRows)
private def box11986_11_gram25_run0 : Option (Grid 12) := box11986_11_gram25_run0Rows.map Grid.ofRows
private theorem box11986_11_gram25_run0_eq : (box11986_11_gram24_left.bind (run row11986Orientation.signs 5 0x90719172217082a0a250)) = box11986_11_gram25_run0 := by decide +kernel

private theorem box11986_11_gram25_run : box11986_11_gram24_left.bind (run row11986Orientation.signs 5 0x90719172217082a0a250) = box11986_11_gram25_run0 :=
  box11986_11_gram25_run0_eq

private def box11986_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram25_run0 0 0 0 10 (81890210280242) false).map Grid.toRows)
private def box11986_11_gram25_left : Option (Grid 12) := box11986_11_gram25_leftRows.map Grid.ofRows
private theorem box11986_11_gram25_left_eq : splitChild? row11986Orientation.signs box11986_11_gram25_run0 0 0 0 10 (81890210280242) false = box11986_11_gram25_left := by decide +kernel

private def box11986_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram25_run0 0 0 0 10 (81890210280242) true).map Grid.toRows)
private def box11986_11_gram25_right : Option (Grid 12) := box11986_11_gram25_rightRows.map Grid.ofRows
private theorem box11986_11_gram25_right_eq : splitChild? row11986Orientation.signs box11986_11_gram25_run0 0 0 0 10 (81890210280242) true = box11986_11_gram25_right := by decide +kernel

private def box11986_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram25_left.bind (run row11986Orientation.signs 32 0x92b6b2964031b980b2704310b07240314310b296b962b980b270b072b296b962b980b270b072b2969072927184a043a0b9802170b07290729071403143a04310b29672858253403143a032a0b980431091729072927190714031b0a8728591a480a37183a2538253917243a032a0a980817021704310b3a870a57285a87580a37183a753a2538253815332a051a0a350a250a130))).map Grid.toRows)
private def box11986_11_gram26_run0 : Option (Grid 12) := box11986_11_gram26_run0Rows.map Grid.ofRows
private theorem box11986_11_gram26_run0_eq : (box11986_11_gram25_left.bind (run row11986Orientation.signs 32 0x92b6b2964031b980b2704310b07240314310b296b962b980b270b072b296b962b980b270b072b2969072927184a043a0b9802170b07290729071403143a04310b29672858253403143a032a0b980431091729072927190714031b0a8728591a480a37183a2538253917243a032a0a980817021704310b3a870a57285a87580a37183a753a2538253815332a051a0a350a250a130)) = box11986_11_gram26_run0 := by decide +kernel

private def box11986_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram26_run0.bind (run row11986Orientation.signs 32 0x92b6b2964031b980b2704310b07240314310b296b962b980b270b072b296b962b980b270b072b2969072927184a043a0b9802170b07290729071403143a04310b29672858253403143a032a0b980431091729072))).map Grid.toRows)
private def box11986_11_gram26_run32 : Option (Grid 12) := box11986_11_gram26_run32Rows.map Grid.ofRows
private theorem box11986_11_gram26_run32_eq : (box11986_11_gram26_run0.bind (run row11986Orientation.signs 32 0x92b6b2964031b980b2704310b07240314310b296b962b980b270b072b296b962b980b270b072b2969072927184a043a0b9802170b07290729071403143a04310b29672858253403143a032a0b980431091729072)) = box11986_11_gram26_run32 := by decide +kernel

private def box11986_11_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram26_run32.bind (run row11986Orientation.signs 10 0x92b6b2964031b980b2704310b07240314310b296))).map Grid.toRows)
private def box11986_11_gram26_run64 : Option (Grid 12) := box11986_11_gram26_run64Rows.map Grid.ofRows
private theorem box11986_11_gram26_run64_eq : (box11986_11_gram26_run32.bind (run row11986Orientation.signs 10 0x92b6b2964031b980b2704310b07240314310b296)) = box11986_11_gram26_run64 := by decide +kernel

private theorem box11986_11_gram26_run : box11986_11_gram25_left.bind (run row11986Orientation.signs 74 0x92b6b2964031b980b2704310b07240314310b296b962b980b270b072b296b962b980b270b072b2969072927184a043a0b9802170b07290729071403143a04310b29672858253403143a032a0b980431091729072927190714031b0a8728591a480a37183a2538253917243a032a0a980817021704310b3a870a57285a87580a37183a753a2538253815332a051a0a350a250a130) = box11986_11_gram26_run64 :=
  run_from_eq row11986Orientation.signs 32 42 0x92b6b2964031b980b2704310b07240314310b296b962b980b270b072b296b962b980b270b072b2969072927184a043a0b9802170b07290729071403143a04310b29672858253403143a032a0b980431091729072927190714031b0a8728591a480a37183a2538253917243a032a0a980817021704310b3a870a57285a87580a37183a753a2538253815332a051a0a350a250a130 box11986_11_gram26_run0_eq (run_from_eq row11986Orientation.signs 32 10 0x92b6b2964031b980b2704310b07240314310b296b962b980b270b072b296b962b980b270b072b2969072927184a043a0b9802170b07290729071403143a04310b29672858253403143a032a0b980431091729072 box11986_11_gram26_run32_eq (box11986_11_gram26_run64_eq))

private def box11986_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram26_run64 0 0 0 5 (120092705581941) false).map Grid.toRows)
private def box11986_11_gram26_left : Option (Grid 12) := box11986_11_gram26_leftRows.map Grid.ofRows
private theorem box11986_11_gram26_left_eq : splitChild? row11986Orientation.signs box11986_11_gram26_run64 0 0 0 5 (120092705581941) false = box11986_11_gram26_left := by decide +kernel

private def box11986_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram26_run64 0 0 0 5 (120092705581941) true).map Grid.toRows)
private def box11986_11_gram26_right : Option (Grid 12) := box11986_11_gram26_rightRows.map Grid.ofRows
private theorem box11986_11_gram26_right_eq : splitChild? row11986Orientation.signs box11986_11_gram26_run64 0 0 0 5 (120092705581941) true = box11986_11_gram26_right := by decide +kernel

private def box11986_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram26_left.bind (run row11986Orientation.signs 28 0xa09490729271403143a0a98097804310409892b670a5728591849084b2a37183825381538053b3729072405154a08490a350a25032505130))).map Grid.toRows)
private def box11986_11_gram27_run0 : Option (Grid 12) := box11986_11_gram27_run0Rows.map Grid.ofRows
private theorem box11986_11_gram27_run0_eq : (box11986_11_gram26_left.bind (run row11986Orientation.signs 28 0xa09490729271403143a0a98097804310409892b670a5728591849084b2a37183825381538053b3729072405154a08490a350a25032505130)) = box11986_11_gram27_run0 := by decide +kernel

private theorem box11986_11_gram27_run : box11986_11_gram26_left.bind (run row11986Orientation.signs 28 0xa09490729271403143a0a98097804310409892b670a5728591849084b2a37183825381538053b3729072405154a08490a350a25032505130) = box11986_11_gram27_run0 :=
  box11986_11_gram27_run0_eq

def box11986_11_gram27 : Tree 12 := .close 28 0xa09490729271403143a0a98097804310409892b670a5728591849084b2a37183825381538053b3729072405154a08490a350a25032505130
private theorem box11986_11_gram27_checked : box11986_11_gram27.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram26_left = true :=
  Tree.checkToFrom_close_eq box11986_11_gram27_run (by decide +kernel)

private def box11986_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram26_right.bind (run row11986Orientation.signs 4 0xa753a7b2a350a250))).map Grid.toRows)
private def box11986_11_gram28_run0 : Option (Grid 12) := box11986_11_gram28_run0Rows.map Grid.ofRows
private theorem box11986_11_gram28_run0_eq : (box11986_11_gram26_right.bind (run row11986Orientation.signs 4 0xa753a7b2a350a250)) = box11986_11_gram28_run0 := by decide +kernel

private theorem box11986_11_gram28_run : box11986_11_gram26_right.bind (run row11986Orientation.signs 4 0xa753a7b2a350a250) = box11986_11_gram28_run0 :=
  box11986_11_gram28_run0_eq

def box11986_11_gram28 : Tree 12 := .close 4 0xa753a7b2a350a250
private theorem box11986_11_gram28_checked : box11986_11_gram28.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box11986_11_gram28_run (by decide +kernel)

def box11986_11_gram26 : Tree 12 := .split 74 0x92b6b2964031b980b2704310b07240314310b296b962b980b270b072b296b962b980b270b072b2969072927184a043a0b9802170b07290729071403143a04310b29672858253403143a032a0b980431091729072927190714031b0a8728591a480a37183a2538253917243a032a0a980817021704310b3a870a57285a87580a37183a753a2538253815332a051a0a350a250a130 0 5 (120092705581941) box11986_11_gram27 box11986_11_gram28
private theorem box11986_11_gram26_checked : box11986_11_gram26.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram25_left = true :=
  Tree.checkToFrom_split_eq box11986_11_gram26_run box11986_11_gram26_left_eq box11986_11_gram26_right_eq box11986_11_gram27_checked box11986_11_gram28_checked

private def box11986_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram25_right.bind (run row11986Orientation.signs 23 0xb27676b29071b2767285825376b29172927132a02170b2767285a253825332a091a451a4a25332a0a980a250a130))).map Grid.toRows)
private def box11986_11_gram29_run0 : Option (Grid 12) := box11986_11_gram29_run0Rows.map Grid.ofRows
private theorem box11986_11_gram29_run0_eq : (box11986_11_gram25_right.bind (run row11986Orientation.signs 23 0xb27676b29071b2767285825376b29172927132a02170b2767285a253825332a091a451a4a25332a0a980a250a130)) = box11986_11_gram29_run0 := by decide +kernel

private theorem box11986_11_gram29_run : box11986_11_gram25_right.bind (run row11986Orientation.signs 23 0xb27676b29071b2767285825376b29172927132a02170b2767285a253825332a091a451a4a25332a0a980a250a130) = box11986_11_gram29_run0 :=
  box11986_11_gram29_run0_eq

private def box11986_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram29_run0 0 0 0 5 (120092705581941) false).map Grid.toRows)
private def box11986_11_gram29_left : Option (Grid 12) := box11986_11_gram29_leftRows.map Grid.ofRows
private theorem box11986_11_gram29_left_eq : splitChild? row11986Orientation.signs box11986_11_gram29_run0 0 0 0 5 (120092705581941) false = box11986_11_gram29_left := by decide +kernel

private def box11986_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram29_run0 0 0 0 5 (120092705581941) true).map Grid.toRows)
private def box11986_11_gram29_right : Option (Grid 12) := box11986_11_gram29_rightRows.map Grid.ofRows
private theorem box11986_11_gram29_right_eq : splitChild? row11986Orientation.signs box11986_11_gram29_run0 0 0 0 5 (120092705581941) true = box11986_11_gram29_right := by decide +kernel

private def box11986_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram29_left.bind (run row11986Orientation.signs 29 0x219792b691a4a19471839172b980a980b870b27081702170b0a8805370539072805292719071a94170a5728591a47183825381533250a1505130))).map Grid.toRows)
private def box11986_11_gram30_run0 : Option (Grid 12) := box11986_11_gram30_run0Rows.map Grid.ofRows
private theorem box11986_11_gram30_run0_eq : (box11986_11_gram29_left.bind (run row11986Orientation.signs 29 0x219792b691a4a19471839172b980a980b870b27081702170b0a8805370539072805292719071a94170a5728591a47183825381533250a1505130)) = box11986_11_gram30_run0 := by decide +kernel

private theorem box11986_11_gram30_run : box11986_11_gram29_left.bind (run row11986Orientation.signs 29 0x219792b691a4a19471839172b980a980b870b27081702170b0a8805370539072805292719071a94170a5728591a47183825381533250a1505130) = box11986_11_gram30_run0 :=
  box11986_11_gram30_run0_eq

def box11986_11_gram30 : Tree 12 := .close 29 0x219792b691a4a19471839172b980a980b870b27081702170b0a8805370539072805292719071a94170a5728591a47183825381533250a1505130
private theorem box11986_11_gram30_checked : box11986_11_gram30.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box11986_11_gram30_run (by decide +kernel)

private def box11986_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram29_right.bind (run row11986Orientation.signs 32 0xa753a7b2a3b2b3a2b37232a0a2b7b296b9629271b980b2702170b0a880a570a57285a8757183a753825381537053917290729052927132a051a09580a350a25021505130))).map Grid.toRows)
private def box11986_11_gram31_run0 : Option (Grid 12) := box11986_11_gram31_run0Rows.map Grid.ofRows
private theorem box11986_11_gram31_run0_eq : (box11986_11_gram29_right.bind (run row11986Orientation.signs 32 0xa753a7b2a3b2b3a2b37232a0a2b7b296b9629271b980b2702170b0a880a570a57285a8757183a753825381537053917290729052927132a051a09580a350a25021505130)) = box11986_11_gram31_run0 := by decide +kernel

private def box11986_11_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram31_run0.bind (run row11986Orientation.signs 2 0xa753a7b2))).map Grid.toRows)
private def box11986_11_gram31_run32 : Option (Grid 12) := box11986_11_gram31_run32Rows.map Grid.ofRows
private theorem box11986_11_gram31_run32_eq : (box11986_11_gram31_run0.bind (run row11986Orientation.signs 2 0xa753a7b2)) = box11986_11_gram31_run32 := by decide +kernel

private theorem box11986_11_gram31_run : box11986_11_gram29_right.bind (run row11986Orientation.signs 34 0xa753a7b2a3b2b3a2b37232a0a2b7b296b9629271b980b2702170b0a880a570a57285a8757183a753825381537053917290729052927132a051a09580a350a25021505130) = box11986_11_gram31_run32 :=
  run_from_eq row11986Orientation.signs 32 2 0xa753a7b2a3b2b3a2b37232a0a2b7b296b9629271b980b2702170b0a880a570a57285a8757183a753825381537053917290729052927132a051a09580a350a25021505130 box11986_11_gram31_run0_eq (box11986_11_gram31_run32_eq)

def box11986_11_gram31 : Tree 12 := .close 34 0xa753a7b2a3b2b3a2b37232a0a2b7b296b9629271b980b2702170b0a880a570a57285a8757183a753825381537053917290729052927132a051a09580a350a25021505130
private theorem box11986_11_gram31_checked : box11986_11_gram31.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram29_right = true :=
  Tree.checkToFrom_close_eq box11986_11_gram31_run (by decide +kernel)

def box11986_11_gram29 : Tree 12 := .split 23 0xb27676b29071b2767285825376b29172927132a02170b2767285a253825332a091a451a4a25332a0a980a250a130 0 5 (120092705581941) box11986_11_gram30 box11986_11_gram31
private theorem box11986_11_gram29_checked : box11986_11_gram29.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram25_right = true :=
  Tree.checkToFrom_split_eq box11986_11_gram29_run box11986_11_gram29_left_eq box11986_11_gram29_right_eq box11986_11_gram30_checked box11986_11_gram31_checked

def box11986_11_gram25 : Tree 12 := .split 5 0x90719172217082a0a250 0 10 (81890210280242) box11986_11_gram26 box11986_11_gram29
private theorem box11986_11_gram25_checked : box11986_11_gram25.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram24_left = true :=
  Tree.checkToFrom_split_eq box11986_11_gram25_run box11986_11_gram25_left_eq box11986_11_gram25_right_eq box11986_11_gram26_checked box11986_11_gram29_checked

private def box11986_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram24_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_11_gram32_run0 : Option (Grid 12) := box11986_11_gram32_run0Rows.map Grid.ofRows
private theorem box11986_11_gram32_run0_eq : (box11986_11_gram24_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_11_gram32_run0 := by decide +kernel

private theorem box11986_11_gram32_run : box11986_11_gram24_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_11_gram32_run0 :=
  box11986_11_gram32_run0_eq

def box11986_11_gram32 : Tree 12 := .close 1 0x5130
private theorem box11986_11_gram32_checked : box11986_11_gram32.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box11986_11_gram32_run (by decide +kernel)

def box11986_11_gram24 : Tree 12 := .split 7 0xa37591a490a440a1a780a130a310 0 5 (136948164337796) box11986_11_gram25 box11986_11_gram32
theorem box11986_11_gram24_checked : box11986_11_gram24.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box11986_11_gram24_run box11986_11_gram24_left_eq box11986_11_gram24_right_eq box11986_11_gram25_checked box11986_11_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
