module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box12.Bounds

/-! # Gram checks for row 11986 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11986_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram23_left.bind (run row11986Orientation.signs 8 0xa37591a490a4a25340a1a780a130a310))).map Grid.toRows)
private def box11986_12_gram24_run0 : Option (Grid 12) := box11986_12_gram24_run0Rows.map Grid.ofRows
private theorem box11986_12_gram24_run0_eq : (box11986_12_gram23_left.bind (run row11986Orientation.signs 8 0xa37591a490a4a25340a1a780a130a310)) = box11986_12_gram24_run0 := by decide +kernel

private theorem box11986_12_gram24_run : box11986_12_gram23_left.bind (run row11986Orientation.signs 8 0xa37591a490a4a25340a1a780a130a310) = box11986_12_gram24_run0 :=
  box11986_12_gram24_run0_eq

private def box11986_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram24_run0 0 0 0 5 (135929107764639) false).map Grid.toRows)
private def box11986_12_gram24_left : Option (Grid 12) := box11986_12_gram24_leftRows.map Grid.ofRows
private theorem box11986_12_gram24_left_eq : splitChild? row11986Orientation.signs box11986_12_gram24_run0 0 0 0 5 (135929107764639) false = box11986_12_gram24_left := by decide +kernel

private def box11986_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram24_run0 0 0 0 5 (135929107764639) true).map Grid.toRows)
private def box11986_12_gram24_right : Option (Grid 12) := box11986_12_gram24_rightRows.map Grid.ofRows
private theorem box11986_12_gram24_right_eq : splitChild? row11986Orientation.signs box11986_12_gram24_run0 0 0 0 5 (135929107764639) true = box11986_12_gram24_right := by decide +kernel

private def box11986_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram24_left.bind (run row11986Orientation.signs 12 0x9071917221707285825332a0a25332a0a25382a032a0a250))).map Grid.toRows)
private def box11986_12_gram25_run0 : Option (Grid 12) := box11986_12_gram25_run0Rows.map Grid.ofRows
private theorem box11986_12_gram25_run0_eq : (box11986_12_gram24_left.bind (run row11986Orientation.signs 12 0x9071917221707285825332a0a25332a0a25382a032a0a250)) = box11986_12_gram25_run0 := by decide +kernel

private theorem box11986_12_gram25_run : box11986_12_gram24_left.bind (run row11986Orientation.signs 12 0x9071917221707285825332a0a25332a0a25382a032a0a250) = box11986_12_gram25_run0 :=
  box11986_12_gram25_run0_eq

private def box11986_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram25_run0 0 0 0 10 (82953978770940) false).map Grid.toRows)
private def box11986_12_gram25_left : Option (Grid 12) := box11986_12_gram25_leftRows.map Grid.ofRows
private theorem box11986_12_gram25_left_eq : splitChild? row11986Orientation.signs box11986_12_gram25_run0 0 0 0 10 (82953978770940) false = box11986_12_gram25_left := by decide +kernel

private def box11986_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram25_run0 0 0 0 10 (82953978770940) true).map Grid.toRows)
private def box11986_12_gram25_right : Option (Grid 12) := box11986_12_gram25_rightRows.map Grid.ofRows
private theorem box11986_12_gram25_right_eq : splitChild? row11986Orientation.signs box11986_12_gram25_run0 0 0 0 10 (82953978770940) true = box11986_12_gram25_right := by decide +kernel

private def box11986_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram25_left.bind (run row11986Orientation.signs 20 0x90729271907191a491729271a98021707285a87580a37183a7538253815332a051a0a350a250a130))).map Grid.toRows)
private def box11986_12_gram26_run0 : Option (Grid 12) := box11986_12_gram26_run0Rows.map Grid.ofRows
private theorem box11986_12_gram26_run0_eq : (box11986_12_gram25_left.bind (run row11986Orientation.signs 20 0x90729271907191a491729271a98021707285a87580a37183a7538253815332a051a0a350a250a130)) = box11986_12_gram26_run0 := by decide +kernel

private theorem box11986_12_gram26_run : box11986_12_gram25_left.bind (run row11986Orientation.signs 20 0x90729271907191a491729271a98021707285a87580a37183a7538253815332a051a0a350a250a130) = box11986_12_gram26_run0 :=
  box11986_12_gram26_run0_eq

private def box11986_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram26_run0 0 0 0 5 (119486143036555) false).map Grid.toRows)
private def box11986_12_gram26_left : Option (Grid 12) := box11986_12_gram26_leftRows.map Grid.ofRows
private theorem box11986_12_gram26_left_eq : splitChild? row11986Orientation.signs box11986_12_gram26_run0 0 0 0 5 (119486143036555) false = box11986_12_gram26_left := by decide +kernel

private def box11986_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram26_run0 0 0 0 5 (119486143036555) true).map Grid.toRows)
private def box11986_12_gram26_right : Option (Grid 12) := box11986_12_gram26_rightRows.map Grid.ofRows
private theorem box11986_12_gram26_right_eq : splitChild? row11986Orientation.signs box11986_12_gram26_run0 0 0 0 5 (119486143036555) true = box11986_12_gram26_right := by decide +kernel

private def box11986_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram26_left.bind (run row11986Orientation.signs 23 0x219792b691a4a19471839172b980a980b27081702170b0a870a57285a8757183a753825381538053a35032505130))).map Grid.toRows)
private def box11986_12_gram27_run0 : Option (Grid 12) := box11986_12_gram27_run0Rows.map Grid.ofRows
private theorem box11986_12_gram27_run0_eq : (box11986_12_gram26_left.bind (run row11986Orientation.signs 23 0x219792b691a4a19471839172b980a980b27081702170b0a870a57285a8757183a753825381538053a35032505130)) = box11986_12_gram27_run0 := by decide +kernel

private theorem box11986_12_gram27_run : box11986_12_gram26_left.bind (run row11986Orientation.signs 23 0x219792b691a4a19471839172b980a980b27081702170b0a870a57285a8757183a753825381538053a35032505130) = box11986_12_gram27_run0 :=
  box11986_12_gram27_run0_eq

def box11986_12_gram27 : Tree 12 := .close 23 0x219792b691a4a19471839172b980a980b27081702170b0a870a57285a8757183a753825381538053a35032505130
private theorem box11986_12_gram27_checked : box11986_12_gram27.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box11986_12_gram27_run (by decide +kernel)

private def box11986_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram26_right.bind (run row11986Orientation.signs 7 0xa1949172a980217080a570a57053))).map Grid.toRows)
private def box11986_12_gram28_run0 : Option (Grid 12) := box11986_12_gram28_run0Rows.map Grid.ofRows
private theorem box11986_12_gram28_run0_eq : (box11986_12_gram26_right.bind (run row11986Orientation.signs 7 0xa1949172a980217080a570a57053)) = box11986_12_gram28_run0 := by decide +kernel

private theorem box11986_12_gram28_run : box11986_12_gram26_right.bind (run row11986Orientation.signs 7 0xa1949172a980217080a570a57053) = box11986_12_gram28_run0 :=
  box11986_12_gram28_run0_eq

def box11986_12_gram28 : Tree 12 := .close 7 0xa1949172a980217080a570a57053
private theorem box11986_12_gram28_checked : box11986_12_gram28.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box11986_12_gram28_run (by decide +kernel)

def box11986_12_gram26 : Tree 12 := .split 20 0x90729271907191a491729271a98021707285a87580a37183a7538253815332a051a0a350a250a130 0 5 (119486143036555) box11986_12_gram27 box11986_12_gram28
private theorem box11986_12_gram26_checked : box11986_12_gram26.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box11986_12_gram26_run box11986_12_gram26_left_eq box11986_12_gram26_right_eq box11986_12_gram27_checked box11986_12_gram28_checked

private def box11986_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram25_right.bind (run row11986Orientation.signs 19 0x91729271217072858253907132a07183a2538153817070a591a451a440a132a0a980a250a130))).map Grid.toRows)
private def box11986_12_gram29_run0 : Option (Grid 12) := box11986_12_gram29_run0Rows.map Grid.ofRows
private theorem box11986_12_gram29_run0_eq : (box11986_12_gram25_right.bind (run row11986Orientation.signs 19 0x91729271217072858253907132a07183a2538153817070a591a451a440a132a0a980a250a130)) = box11986_12_gram29_run0 := by decide +kernel

private theorem box11986_12_gram29_run : box11986_12_gram25_right.bind (run row11986Orientation.signs 19 0x91729271217072858253907132a07183a2538153817070a591a451a440a132a0a980a250a130) = box11986_12_gram29_run0 :=
  box11986_12_gram29_run0_eq

private def box11986_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram29_run0 0 0 0 5 (119486143036555) false).map Grid.toRows)
private def box11986_12_gram29_left : Option (Grid 12) := box11986_12_gram29_leftRows.map Grid.ofRows
private theorem box11986_12_gram29_left_eq : splitChild? row11986Orientation.signs box11986_12_gram29_run0 0 0 0 5 (119486143036555) false = box11986_12_gram29_left := by decide +kernel

private def box11986_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram29_run0 0 0 0 5 (119486143036555) true).map Grid.toRows)
private def box11986_12_gram29_right : Option (Grid 12) := box11986_12_gram29_rightRows.map Grid.ofRows
private theorem box11986_12_gram29_right_eq : splitChild? row11986Orientation.signs box11986_12_gram29_run0 0 0 0 5 (119486143036555) true = box11986_12_gram29_right := by decide +kernel

private def box11986_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram29_left.bind (run row11986Orientation.signs 32 0x542154a051a021a051204298219792b691a4a194718391729271405184a054a08490b980a9809780b870b27081702170b0a891a4718380537053917290728052927190714051a94154a08170217070a57285a87591a47183a75382538153917271324051a94154a0a350a2503250a15021505130))).map Grid.toRows)
private def box11986_12_gram30_run0 : Option (Grid 12) := box11986_12_gram30_run0Rows.map Grid.ofRows
private theorem box11986_12_gram30_run0_eq : (box11986_12_gram29_left.bind (run row11986Orientation.signs 32 0x542154a051a021a051204298219792b691a4a194718391729271405184a054a08490b980a9809780b870b27081702170b0a891a4718380537053917290728052927190714051a94154a08170217070a57285a87591a47183a75382538153917271324051a94154a0a350a2503250a15021505130)) = box11986_12_gram30_run0 := by decide +kernel

private def box11986_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram30_run0.bind (run row11986Orientation.signs 26 0x542154a051a021a051204298219792b691a4a194718391729271405184a054a08490b980a9809780b870b27081702170b0a891a4))).map Grid.toRows)
private def box11986_12_gram30_run32 : Option (Grid 12) := box11986_12_gram30_run32Rows.map Grid.ofRows
private theorem box11986_12_gram30_run32_eq : (box11986_12_gram30_run0.bind (run row11986Orientation.signs 26 0x542154a051a021a051204298219792b691a4a194718391729271405184a054a08490b980a9809780b870b27081702170b0a891a4)) = box11986_12_gram30_run32 := by decide +kernel

private theorem box11986_12_gram30_run : box11986_12_gram29_left.bind (run row11986Orientation.signs 58 0x542154a051a021a051204298219792b691a4a194718391729271405184a054a08490b980a9809780b870b27081702170b0a891a4718380537053917290728052927190714051a94154a08170217070a57285a87591a47183a75382538153917271324051a94154a0a350a2503250a15021505130) = box11986_12_gram30_run32 :=
  run_from_eq row11986Orientation.signs 32 26 0x542154a051a021a051204298219792b691a4a194718391729271405184a054a08490b980a9809780b870b27081702170b0a891a4718380537053917290728052927190714051a94154a08170217070a57285a87591a47183a75382538153917271324051a94154a0a350a2503250a15021505130 box11986_12_gram30_run0_eq (box11986_12_gram30_run32_eq)

def box11986_12_gram30 : Tree 12 := .close 58 0x542154a051a021a051204298219792b691a4a194718391729271405184a054a08490b980a9809780b870b27081702170b0a891a4718380537053917290728052927190714051a94154a08170217070a57285a87591a47183a75382538153917271324051a94154a0a350a2503250a15021505130
private theorem box11986_12_gram30_checked : box11986_12_gram30.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box11986_12_gram30_run (by decide +kernel)

private def box11986_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram29_right.bind (run row11986Orientation.signs 32 0x72baa2b7b296b9629271b980217092b6b29672859172907292719071b970b270b0a880a570a5a8757183a75382538153705390729052927132a051a09580a350a25021505130))).map Grid.toRows)
private def box11986_12_gram31_run0 : Option (Grid 12) := box11986_12_gram31_run0Rows.map Grid.ofRows
private theorem box11986_12_gram31_run0_eq : (box11986_12_gram29_right.bind (run row11986Orientation.signs 32 0x72baa2b7b296b9629271b980217092b6b29672859172907292719071b970b270b0a880a570a5a8757183a75382538153705390729052927132a051a09580a350a25021505130)) = box11986_12_gram31_run0 := by decide +kernel

private def box11986_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram31_run0.bind (run row11986Orientation.signs 3 0x72baa2b7b296))).map Grid.toRows)
private def box11986_12_gram31_run32 : Option (Grid 12) := box11986_12_gram31_run32Rows.map Grid.ofRows
private theorem box11986_12_gram31_run32_eq : (box11986_12_gram31_run0.bind (run row11986Orientation.signs 3 0x72baa2b7b296)) = box11986_12_gram31_run32 := by decide +kernel

private theorem box11986_12_gram31_run : box11986_12_gram29_right.bind (run row11986Orientation.signs 35 0x72baa2b7b296b9629271b980217092b6b29672859172907292719071b970b270b0a880a570a5a8757183a75382538153705390729052927132a051a09580a350a25021505130) = box11986_12_gram31_run32 :=
  run_from_eq row11986Orientation.signs 32 3 0x72baa2b7b296b9629271b980217092b6b29672859172907292719071b970b270b0a880a570a5a8757183a75382538153705390729052927132a051a09580a350a25021505130 box11986_12_gram31_run0_eq (box11986_12_gram31_run32_eq)

def box11986_12_gram31 : Tree 12 := .close 35 0x72baa2b7b296b9629271b980217092b6b29672859172907292719071b970b270b0a880a570a5a8757183a75382538153705390729052927132a051a09580a350a25021505130
private theorem box11986_12_gram31_checked : box11986_12_gram31.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box11986_12_gram31_run (by decide +kernel)

def box11986_12_gram29 : Tree 12 := .split 19 0x91729271217072858253907132a07183a2538153817070a591a451a440a132a0a980a250a130 0 5 (119486143036555) box11986_12_gram30 box11986_12_gram31
private theorem box11986_12_gram29_checked : box11986_12_gram29.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram25_right = true :=
  Tree.checkToFrom_split_eq box11986_12_gram29_run box11986_12_gram29_left_eq box11986_12_gram29_right_eq box11986_12_gram30_checked box11986_12_gram31_checked

def box11986_12_gram25 : Tree 12 := .split 12 0x9071917221707285825332a0a25332a0a25382a032a0a250 0 10 (82953978770940) box11986_12_gram26 box11986_12_gram29
private theorem box11986_12_gram25_checked : box11986_12_gram25.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box11986_12_gram25_run box11986_12_gram25_left_eq box11986_12_gram25_right_eq box11986_12_gram26_checked box11986_12_gram29_checked

private def box11986_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram24_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_12_gram32_run0 : Option (Grid 12) := box11986_12_gram32_run0Rows.map Grid.ofRows
private theorem box11986_12_gram32_run0_eq : (box11986_12_gram24_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_12_gram32_run0 := by decide +kernel

private theorem box11986_12_gram32_run : box11986_12_gram24_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_12_gram32_run0 :=
  box11986_12_gram32_run0_eq

def box11986_12_gram32 : Tree 12 := .close 1 0x5130
private theorem box11986_12_gram32_checked : box11986_12_gram32.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box11986_12_gram32_run (by decide +kernel)

def box11986_12_gram24 : Tree 12 := .split 8 0xa37591a490a4a25340a1a780a130a310 0 5 (135929107764639) box11986_12_gram25 box11986_12_gram32
theorem box11986_12_gram24_checked : box11986_12_gram24.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box11986_12_gram24_run box11986_12_gram24_left_eq box11986_12_gram24_right_eq box11986_12_gram25_checked box11986_12_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
