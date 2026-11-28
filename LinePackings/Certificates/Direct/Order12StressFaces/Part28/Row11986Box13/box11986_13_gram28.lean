module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box13.Bounds

/-! # Gram checks for row 11986 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11986_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_13_gram27_left.bind (run row11986Orientation.signs 7 0xa37591a490a440a1a780a130a310))).map Grid.toRows)
private def box11986_13_gram28_run0 : Option (Grid 12) := box11986_13_gram28_run0Rows.map Grid.ofRows
private theorem box11986_13_gram28_run0_eq : (box11986_13_gram27_left.bind (run row11986Orientation.signs 7 0xa37591a490a440a1a780a130a310)) = box11986_13_gram28_run0 := by decide +kernel

private theorem box11986_13_gram28_run : box11986_13_gram27_left.bind (run row11986Orientation.signs 7 0xa37591a490a440a1a780a130a310) = box11986_13_gram28_run0 :=
  box11986_13_gram28_run0_eq

private def box11986_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_13_gram28_run0 0 0 0 5 (134900270631387) false).map Grid.toRows)
private def box11986_13_gram28_left : Option (Grid 12) := box11986_13_gram28_leftRows.map Grid.ofRows
private theorem box11986_13_gram28_left_eq : splitChild? row11986Orientation.signs box11986_13_gram28_run0 0 0 0 5 (134900270631387) false = box11986_13_gram28_left := by decide +kernel

private def box11986_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_13_gram28_run0 0 0 0 5 (134900270631387) true).map Grid.toRows)
private def box11986_13_gram28_right : Option (Grid 12) := box11986_13_gram28_rightRows.map Grid.ofRows
private theorem box11986_13_gram28_right_eq : splitChild? row11986Orientation.signs box11986_13_gram28_run0 0 0 0 5 (134900270631387) true = box11986_13_gram28_right := by decide +kernel

private def box11986_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_13_gram28_left.bind (run row11986Orientation.signs 12 0x9071917221707285825395a882a5a875a75332a0a350a250))).map Grid.toRows)
private def box11986_13_gram29_run0 : Option (Grid 12) := box11986_13_gram29_run0Rows.map Grid.ofRows
private theorem box11986_13_gram29_run0_eq : (box11986_13_gram28_left.bind (run row11986Orientation.signs 12 0x9071917221707285825395a882a5a875a75332a0a350a250)) = box11986_13_gram29_run0 := by decide +kernel

private theorem box11986_13_gram29_run : box11986_13_gram28_left.bind (run row11986Orientation.signs 12 0x9071917221707285825395a882a5a875a75332a0a350a250) = box11986_13_gram29_run0 :=
  box11986_13_gram29_run0_eq

private def box11986_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_13_gram29_run0 0 0 0 10 (84031182137086) false).map Grid.toRows)
private def box11986_13_gram29_left : Option (Grid 12) := box11986_13_gram29_leftRows.map Grid.ofRows
private theorem box11986_13_gram29_left_eq : splitChild? row11986Orientation.signs box11986_13_gram29_run0 0 0 0 10 (84031182137086) false = box11986_13_gram29_left := by decide +kernel

private def box11986_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_13_gram29_run0 0 0 0 10 (84031182137086) true).map Grid.toRows)
private def box11986_13_gram29_right : Option (Grid 12) := box11986_13_gram29_rightRows.map Grid.ofRows
private theorem box11986_13_gram29_right_eq : splitChild? row11986Orientation.signs box11986_13_gram29_run0 0 0 0 10 (84031182137086) true = box11986_13_gram29_right := by decide +kernel

private def box11986_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_13_gram29_left.bind (run row11986Orientation.signs 25 0x90729052403143a09580927190712170431095a87285a87591a480a37183a7538253815340a132a051a0a980a350a250a130))).map Grid.toRows)
private def box11986_13_gram30_run0 : Option (Grid 12) := box11986_13_gram30_run0Rows.map Grid.ofRows
private theorem box11986_13_gram30_run0_eq : (box11986_13_gram29_left.bind (run row11986Orientation.signs 25 0x90729052403143a09580927190712170431095a87285a87591a480a37183a7538253815340a132a051a0a980a350a250a130)) = box11986_13_gram30_run0 := by decide +kernel

private theorem box11986_13_gram30_run : box11986_13_gram29_left.bind (run row11986Orientation.signs 25 0x90729052403143a09580927190712170431095a87285a87591a480a37183a7538253815340a132a051a0a980a350a250a130) = box11986_13_gram30_run0 :=
  box11986_13_gram30_run0_eq

private def box11986_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_13_gram30_run0 0 0 0 5 (118873154208745) false).map Grid.toRows)
private def box11986_13_gram30_left : Option (Grid 12) := box11986_13_gram30_leftRows.map Grid.ofRows
private theorem box11986_13_gram30_left_eq : splitChild? row11986Orientation.signs box11986_13_gram30_run0 0 0 0 5 (118873154208745) false = box11986_13_gram30_left := by decide +kernel

private def box11986_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_13_gram30_run0 0 0 0 5 (118873154208745) true).map Grid.toRows)
private def box11986_13_gram30_right : Option (Grid 12) := box11986_13_gram30_rightRows.map Grid.ofRows
private theorem box11986_13_gram30_right_eq : splitChild? row11986Orientation.signs box11986_13_gram30_run0 0 0 0 5 (118873154208745) true = box11986_13_gram30_right := by decide +kernel

private def box11986_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_13_gram30_left.bind (run row11986Orientation.signs 32 0x92b69271b9809780b270217091a4a194908471837053917290729271405184a054a08490a98081702170b0a872857085a8757183a753825381538053405154a0a35032505130))).map Grid.toRows)
private def box11986_13_gram31_run0 : Option (Grid 12) := box11986_13_gram31_run0Rows.map Grid.ofRows
private theorem box11986_13_gram31_run0_eq : (box11986_13_gram30_left.bind (run row11986Orientation.signs 32 0x92b69271b9809780b270217091a4a194908471837053917290729271405184a054a08490a98081702170b0a872857085a8757183a753825381538053405154a0a35032505130)) = box11986_13_gram31_run0 := by decide +kernel

private def box11986_13_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_13_gram31_run0.bind (run row11986Orientation.signs 3 0x92b69271b980))).map Grid.toRows)
private def box11986_13_gram31_run32 : Option (Grid 12) := box11986_13_gram31_run32Rows.map Grid.ofRows
private theorem box11986_13_gram31_run32_eq : (box11986_13_gram31_run0.bind (run row11986Orientation.signs 3 0x92b69271b980)) = box11986_13_gram31_run32 := by decide +kernel

private theorem box11986_13_gram31_run : box11986_13_gram30_left.bind (run row11986Orientation.signs 35 0x92b69271b9809780b270217091a4a194908471837053917290729271405184a054a08490a98081702170b0a872857085a8757183a753825381538053405154a0a35032505130) = box11986_13_gram31_run32 :=
  run_from_eq row11986Orientation.signs 32 3 0x92b69271b9809780b270217091a4a194908471837053917290729271405184a054a08490a98081702170b0a872857085a8757183a753825381538053405154a0a35032505130 box11986_13_gram31_run0_eq (box11986_13_gram31_run32_eq)

def box11986_13_gram31 : Tree 12 := .close 35 0x92b69271b9809780b270217091a4a194908471837053917290729271405184a054a08490a98081702170b0a872857085a8757183a753825381538053405154a0a35032505130
private theorem box11986_13_gram31_checked : box11986_13_gram31.checkToFrom row11986Orientation.signs (fun _ => false) box11986_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box11986_13_gram31_run (by decide +kernel)

private def box11986_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_13_gram30_right.bind (run row11986Orientation.signs 22 0x92b69271b980b2702170b0a8b8a780a570a57285a8757183a75382538153a053705332a051a0a350a2505130))).map Grid.toRows)
private def box11986_13_gram32_run0 : Option (Grid 12) := box11986_13_gram32_run0Rows.map Grid.ofRows
private theorem box11986_13_gram32_run0_eq : (box11986_13_gram30_right.bind (run row11986Orientation.signs 22 0x92b69271b980b2702170b0a8b8a780a570a57285a8757183a75382538153a053705332a051a0a350a2505130)) = box11986_13_gram32_run0 := by decide +kernel

private theorem box11986_13_gram32_run : box11986_13_gram30_right.bind (run row11986Orientation.signs 22 0x92b69271b980b2702170b0a8b8a780a570a57285a8757183a75382538153a053705332a051a0a350a2505130) = box11986_13_gram32_run0 :=
  box11986_13_gram32_run0_eq

def box11986_13_gram32 : Tree 12 := .close 22 0x92b69271b980b2702170b0a8b8a780a570a57285a8757183a75382538153a053705332a051a0a350a2505130
private theorem box11986_13_gram32_checked : box11986_13_gram32.checkToFrom row11986Orientation.signs (fun _ => false) box11986_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box11986_13_gram32_run (by decide +kernel)

def box11986_13_gram30 : Tree 12 := .split 25 0x90729052403143a09580927190712170431095a87285a87591a480a37183a7538253815340a132a051a0a980a350a250a130 0 5 (118873154208745) box11986_13_gram31 box11986_13_gram32
private theorem box11986_13_gram30_checked : box11986_13_gram30.checkToFrom row11986Orientation.signs (fun _ => false) box11986_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box11986_13_gram30_run box11986_13_gram30_left_eq box11986_13_gram30_right_eq box11986_13_gram31_checked box11986_13_gram32_checked

private def box11986_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_13_gram29_right.bind (run row11986Orientation.signs 18 0x7285a25382539172927132a0a980907191a451a47183a253815332a051a0a980a250a130))).map Grid.toRows)
private def box11986_13_gram33_run0 : Option (Grid 12) := box11986_13_gram33_run0Rows.map Grid.ofRows
private theorem box11986_13_gram33_run0_eq : (box11986_13_gram29_right.bind (run row11986Orientation.signs 18 0x7285a25382539172927132a0a980907191a451a47183a253815332a051a0a980a250a130)) = box11986_13_gram33_run0 := by decide +kernel

private theorem box11986_13_gram33_run : box11986_13_gram29_right.bind (run row11986Orientation.signs 18 0x7285a25382539172927132a0a980907191a451a47183a253815332a051a0a980a250a130) = box11986_13_gram33_run0 :=
  box11986_13_gram33_run0_eq

private def box11986_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_13_gram33_run0 0 0 0 5 (118873154208745) false).map Grid.toRows)
private def box11986_13_gram33_left : Option (Grid 12) := box11986_13_gram33_leftRows.map Grid.ofRows
private theorem box11986_13_gram33_left_eq : splitChild? row11986Orientation.signs box11986_13_gram33_run0 0 0 0 5 (118873154208745) false = box11986_13_gram33_left := by decide +kernel

private def box11986_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_13_gram33_run0 0 0 0 5 (118873154208745) true).map Grid.toRows)
private def box11986_13_gram33_right : Option (Grid 12) := box11986_13_gram33_rightRows.map Grid.ofRows
private theorem box11986_13_gram33_right_eq : splitChild? row11986Orientation.signs box11986_13_gram33_run0 0 0 0 5 (118873154208745) true = box11986_13_gram33_right := by decide +kernel

private def box11986_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_13_gram33_left.bind (run row11986Orientation.signs 32 0x874374b243b2b4a2b3a2b472b37243218490b270b0a84298219792b6b2969172b0729072b9629271405154a042a08490b98097807480b870b27074bab0a892b6b296918490847183917290729271405184a054a08490b980b480b870b27081702170b0a8805370539072805292719071405184a054a070a57285a87591a47183a7538253815391727132405154a0a350a2503250a15021505130))).map Grid.toRows)
private def box11986_13_gram34_run0 : Option (Grid 12) := box11986_13_gram34_run0Rows.map Grid.ofRows
private theorem box11986_13_gram34_run0_eq : (box11986_13_gram33_left.bind (run row11986Orientation.signs 32 0x874374b243b2b4a2b3a2b472b37243218490b270b0a84298219792b6b2969172b0729072b9629271405154a042a08490b98097807480b870b27074bab0a892b6b296918490847183917290729271405184a054a08490b980b480b870b27081702170b0a8805370539072805292719071405184a054a070a57285a87591a47183a7538253815391727132405154a0a350a2503250a15021505130)) = box11986_13_gram34_run0 := by decide +kernel

private def box11986_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_13_gram34_run0.bind (run row11986Orientation.signs 32 0x874374b243b2b4a2b3a2b472b37243218490b270b0a84298219792b6b2969172b0729072b9629271405154a042a08490b98097807480b870b27074bab0a892b6b296918490847183917290729271405184a054a08490b980b480))).map Grid.toRows)
private def box11986_13_gram34_run32 : Option (Grid 12) := box11986_13_gram34_run32Rows.map Grid.ofRows
private theorem box11986_13_gram34_run32_eq : (box11986_13_gram34_run0.bind (run row11986Orientation.signs 32 0x874374b243b2b4a2b3a2b472b37243218490b270b0a84298219792b6b2969172b0729072b9629271405154a042a08490b98097807480b870b27074bab0a892b6b296918490847183917290729271405184a054a08490b980b480)) = box11986_13_gram34_run32 := by decide +kernel

private def box11986_13_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_13_gram34_run32.bind (run row11986Orientation.signs 13 0x874374b243b2b4a2b3a2b472b37243218490b270b0a842982197))).map Grid.toRows)
private def box11986_13_gram34_run64 : Option (Grid 12) := box11986_13_gram34_run64Rows.map Grid.ofRows
private theorem box11986_13_gram34_run64_eq : (box11986_13_gram34_run32.bind (run row11986Orientation.signs 13 0x874374b243b2b4a2b3a2b472b37243218490b270b0a842982197)) = box11986_13_gram34_run64 := by decide +kernel

private theorem box11986_13_gram34_run : box11986_13_gram33_left.bind (run row11986Orientation.signs 77 0x874374b243b2b4a2b3a2b472b37243218490b270b0a84298219792b6b2969172b0729072b9629271405154a042a08490b98097807480b870b27074bab0a892b6b296918490847183917290729271405184a054a08490b980b480b870b27081702170b0a8805370539072805292719071405184a054a070a57285a87591a47183a7538253815391727132405154a0a350a2503250a15021505130) = box11986_13_gram34_run64 :=
  run_from_eq row11986Orientation.signs 32 45 0x874374b243b2b4a2b3a2b472b37243218490b270b0a84298219792b6b2969172b0729072b9629271405154a042a08490b98097807480b870b27074bab0a892b6b296918490847183917290729271405184a054a08490b980b480b870b27081702170b0a8805370539072805292719071405184a054a070a57285a87591a47183a7538253815391727132405154a0a350a2503250a15021505130 box11986_13_gram34_run0_eq (run_from_eq row11986Orientation.signs 32 13 0x874374b243b2b4a2b3a2b472b37243218490b270b0a84298219792b6b2969172b0729072b9629271405154a042a08490b98097807480b870b27074bab0a892b6b296918490847183917290729271405184a054a08490b980b480 box11986_13_gram34_run32_eq (box11986_13_gram34_run64_eq))

def box11986_13_gram34 : Tree 12 := .close 77 0x874374b243b2b4a2b3a2b472b37243218490b270b0a84298219792b6b2969172b0729072b9629271405154a042a08490b98097807480b870b27074bab0a892b6b296918490847183917290729271405184a054a08490b980b480b870b27081702170b0a8805370539072805292719071405184a054a070a57285a87591a47183a7538253815391727132405154a0a350a2503250a15021505130
private theorem box11986_13_gram34_checked : box11986_13_gram34.checkToFrom row11986Orientation.signs (fun _ => false) box11986_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box11986_13_gram34_run (by decide +kernel)

private def box11986_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_13_gram33_right.bind (run row11986Orientation.signs 32 0xa375a7b2b296b9629271b980b2702170b296728571838253917290729271907132a0b97081702170b0a882a580a570a57285a8757183a753a253825381537053917290729052927132a051a09580a350a25021505130))).map Grid.toRows)
private def box11986_13_gram35_run0 : Option (Grid 12) := box11986_13_gram35_run0Rows.map Grid.ofRows
private theorem box11986_13_gram35_run0_eq : (box11986_13_gram33_right.bind (run row11986Orientation.signs 32 0xa375a7b2b296b9629271b980b2702170b296728571838253917290729271907132a0b97081702170b0a882a580a570a57285a8757183a753a253825381537053917290729052927132a051a09580a350a25021505130)) = box11986_13_gram35_run0 := by decide +kernel

private def box11986_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_13_gram35_run0.bind (run row11986Orientation.signs 11 0xa375a7b2b296b9629271b980b2702170b29672857183))).map Grid.toRows)
private def box11986_13_gram35_run32 : Option (Grid 12) := box11986_13_gram35_run32Rows.map Grid.ofRows
private theorem box11986_13_gram35_run32_eq : (box11986_13_gram35_run0.bind (run row11986Orientation.signs 11 0xa375a7b2b296b9629271b980b2702170b29672857183)) = box11986_13_gram35_run32 := by decide +kernel

private theorem box11986_13_gram35_run : box11986_13_gram33_right.bind (run row11986Orientation.signs 43 0xa375a7b2b296b9629271b980b2702170b296728571838253917290729271907132a0b97081702170b0a882a580a570a57285a8757183a753a253825381537053917290729052927132a051a09580a350a25021505130) = box11986_13_gram35_run32 :=
  run_from_eq row11986Orientation.signs 32 11 0xa375a7b2b296b9629271b980b2702170b296728571838253917290729271907132a0b97081702170b0a882a580a570a57285a8757183a753a253825381537053917290729052927132a051a09580a350a25021505130 box11986_13_gram35_run0_eq (box11986_13_gram35_run32_eq)

def box11986_13_gram35 : Tree 12 := .close 43 0xa375a7b2b296b9629271b980b2702170b296728571838253917290729271907132a0b97081702170b0a882a580a570a57285a8757183a753a253825381537053917290729052927132a051a09580a350a25021505130
private theorem box11986_13_gram35_checked : box11986_13_gram35.checkToFrom row11986Orientation.signs (fun _ => false) box11986_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box11986_13_gram35_run (by decide +kernel)

def box11986_13_gram33 : Tree 12 := .split 18 0x7285a25382539172927132a0a980907191a451a47183a253815332a051a0a980a250a130 0 5 (118873154208745) box11986_13_gram34 box11986_13_gram35
private theorem box11986_13_gram33_checked : box11986_13_gram33.checkToFrom row11986Orientation.signs (fun _ => false) box11986_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box11986_13_gram33_run box11986_13_gram33_left_eq box11986_13_gram33_right_eq box11986_13_gram34_checked box11986_13_gram35_checked

def box11986_13_gram29 : Tree 12 := .split 12 0x9071917221707285825395a882a5a875a75332a0a350a250 0 10 (84031182137086) box11986_13_gram30 box11986_13_gram33
private theorem box11986_13_gram29_checked : box11986_13_gram29.checkToFrom row11986Orientation.signs (fun _ => false) box11986_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box11986_13_gram29_run box11986_13_gram29_left_eq box11986_13_gram29_right_eq box11986_13_gram30_checked box11986_13_gram33_checked

private def box11986_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_13_gram28_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_13_gram36_run0 : Option (Grid 12) := box11986_13_gram36_run0Rows.map Grid.ofRows
private theorem box11986_13_gram36_run0_eq : (box11986_13_gram28_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_13_gram36_run0 := by decide +kernel

private theorem box11986_13_gram36_run : box11986_13_gram28_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_13_gram36_run0 :=
  box11986_13_gram36_run0_eq

def box11986_13_gram36 : Tree 12 := .close 1 0x5130
private theorem box11986_13_gram36_checked : box11986_13_gram36.checkToFrom row11986Orientation.signs (fun _ => false) box11986_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box11986_13_gram36_run (by decide +kernel)

def box11986_13_gram28 : Tree 12 := .split 7 0xa37591a490a440a1a780a130a310 0 5 (134900270631387) box11986_13_gram29 box11986_13_gram36
theorem box11986_13_gram28_checked : box11986_13_gram28.checkToFrom row11986Orientation.signs (fun _ => false) box11986_13_gram27_left = true :=
  Tree.checkToFrom_split_eq box11986_13_gram28_run box11986_13_gram28_left_eq box11986_13_gram28_right_eq box11986_13_gram29_checked box11986_13_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
