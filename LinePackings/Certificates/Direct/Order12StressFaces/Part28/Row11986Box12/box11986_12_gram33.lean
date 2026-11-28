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
private def box11986_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram23_right.bind (run row11986Orientation.signs 2 0xa130a310))).map Grid.toRows)
private def box11986_12_gram33_run0 : Option (Grid 12) := box11986_12_gram33_run0Rows.map Grid.ofRows
private theorem box11986_12_gram33_run0_eq : (box11986_12_gram23_right.bind (run row11986Orientation.signs 2 0xa130a310)) = box11986_12_gram33_run0 := by decide +kernel

private theorem box11986_12_gram33_run : box11986_12_gram23_right.bind (run row11986Orientation.signs 2 0xa130a310) = box11986_12_gram33_run0 :=
  box11986_12_gram33_run0_eq

private def box11986_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram33_run0 0 0 0 5 (135929107764639) false).map Grid.toRows)
private def box11986_12_gram33_left : Option (Grid 12) := box11986_12_gram33_leftRows.map Grid.ofRows
private theorem box11986_12_gram33_left_eq : splitChild? row11986Orientation.signs box11986_12_gram33_run0 0 0 0 5 (135929107764639) false = box11986_12_gram33_left := by decide +kernel

private def box11986_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram33_run0 0 0 0 5 (135929107764639) true).map Grid.toRows)
private def box11986_12_gram33_right : Option (Grid 12) := box11986_12_gram33_rightRows.map Grid.ofRows
private theorem box11986_12_gram33_right_eq : splitChild? row11986Orientation.signs box11986_12_gram33_run0 0 0 0 5 (135929107764639) true = box11986_12_gram33_right := by decide +kernel

private theorem box11986_12_gram34_run : box11986_12_gram33_left.bind (run row11986Orientation.signs 0 0x0) = box11986_12_gram33_left :=
  run_from_zero row11986Orientation.signs 0 box11986_12_gram33_left

private def box11986_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram33_left 0 0 0 10 (118850141958854) false).map Grid.toRows)
private def box11986_12_gram34_left : Option (Grid 12) := box11986_12_gram34_leftRows.map Grid.ofRows
private theorem box11986_12_gram34_left_eq : splitChild? row11986Orientation.signs box11986_12_gram33_left 0 0 0 10 (118850141958854) false = box11986_12_gram34_left := by decide +kernel

private def box11986_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram33_left 0 0 0 10 (118850141958854) true).map Grid.toRows)
private def box11986_12_gram34_right : Option (Grid 12) := box11986_12_gram34_rightRows.map Grid.ofRows
private theorem box11986_12_gram34_right_eq : splitChild? row11986Orientation.signs box11986_12_gram33_left 0 0 0 10 (118850141958854) true = box11986_12_gram34_right := by decide +kernel

private def box11986_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram34_left.bind (run row11986Orientation.signs 12 0xa98091a451a490719041a130a37591a440a1a780a130a310))).map Grid.toRows)
private def box11986_12_gram35_run0 : Option (Grid 12) := box11986_12_gram35_run0Rows.map Grid.ofRows
private theorem box11986_12_gram35_run0_eq : (box11986_12_gram34_left.bind (run row11986Orientation.signs 12 0xa98091a451a490719041a130a37591a440a1a780a130a310)) = box11986_12_gram35_run0 := by decide +kernel

private theorem box11986_12_gram35_run : box11986_12_gram34_left.bind (run row11986Orientation.signs 12 0xa98091a451a490719041a130a37591a440a1a780a130a310) = box11986_12_gram35_run0 :=
  box11986_12_gram35_run0_eq

private def box11986_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram35_run0 0 0 0 5 (119486143036555) false).map Grid.toRows)
private def box11986_12_gram35_left : Option (Grid 12) := box11986_12_gram35_leftRows.map Grid.ofRows
private theorem box11986_12_gram35_left_eq : splitChild? row11986Orientation.signs box11986_12_gram35_run0 0 0 0 5 (119486143036555) false = box11986_12_gram35_left := by decide +kernel

private def box11986_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram35_run0 0 0 0 5 (119486143036555) true).map Grid.toRows)
private def box11986_12_gram35_right : Option (Grid 12) := box11986_12_gram35_rightRows.map Grid.ofRows
private theorem box11986_12_gram35_right_eq : splitChild? row11986Orientation.signs box11986_12_gram35_run0 0 0 0 5 (119486143036555) true = box11986_12_gram35_right := by decide +kernel

private def box11986_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram35_left.bind (run row11986Orientation.signs 32 0x917474b2b4729172b27197807480429792b6b296b1a490849072b9629271407142a08490b9809780b4807480b870b27084ba74bab0a8b29691a49084718390729271405184a054a08490b980b480b87081702170a940b0a8728582538053705391729072927190714051a941803184a054a08170325090a870a57285a87591a47183a753825381539172405154a082a032a0a350a250a15021505130))).map Grid.toRows)
private def box11986_12_gram36_run0 : Option (Grid 12) := box11986_12_gram36_run0Rows.map Grid.ofRows
private theorem box11986_12_gram36_run0_eq : (box11986_12_gram35_left.bind (run row11986Orientation.signs 32 0x917474b2b4729172b27197807480429792b6b296b1a490849072b9629271407142a08490b9809780b4807480b870b27084ba74bab0a8b29691a49084718390729271405184a054a08490b980b480b87081702170a940b0a8728582538053705391729072927190714051a941803184a054a08170325090a870a57285a87591a47183a753825381539172405154a082a032a0a350a250a15021505130)) = box11986_12_gram36_run0 := by decide +kernel

private def box11986_12_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram36_run0.bind (run row11986Orientation.signs 32 0x917474b2b4729172b27197807480429792b6b296b1a490849072b9629271407142a08490b9809780b4807480b870b27084ba74bab0a8b29691a49084718390729271405184a054a08490b980b480b87081702170a940b0a872858253))).map Grid.toRows)
private def box11986_12_gram36_run32 : Option (Grid 12) := box11986_12_gram36_run32Rows.map Grid.ofRows
private theorem box11986_12_gram36_run32_eq : (box11986_12_gram36_run0.bind (run row11986Orientation.signs 32 0x917474b2b4729172b27197807480429792b6b296b1a490849072b9629271407142a08490b9809780b4807480b870b27084ba74bab0a8b29691a49084718390729271405184a054a08490b980b480b87081702170a940b0a872858253)) = box11986_12_gram36_run32 := by decide +kernel

private def box11986_12_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram36_run32.bind (run row11986Orientation.signs 14 0x917474b2b4729172b27197807480429792b6b296b1a490849072b962))).map Grid.toRows)
private def box11986_12_gram36_run64 : Option (Grid 12) := box11986_12_gram36_run64Rows.map Grid.ofRows
private theorem box11986_12_gram36_run64_eq : (box11986_12_gram36_run32.bind (run row11986Orientation.signs 14 0x917474b2b4729172b27197807480429792b6b296b1a490849072b962)) = box11986_12_gram36_run64 := by decide +kernel

private theorem box11986_12_gram36_run : box11986_12_gram35_left.bind (run row11986Orientation.signs 78 0x917474b2b4729172b27197807480429792b6b296b1a490849072b9629271407142a08490b9809780b4807480b870b27084ba74bab0a8b29691a49084718390729271405184a054a08490b980b480b87081702170a940b0a8728582538053705391729072927190714051a941803184a054a08170325090a870a57285a87591a47183a753825381539172405154a082a032a0a350a250a15021505130) = box11986_12_gram36_run64 :=
  run_from_eq row11986Orientation.signs 32 46 0x917474b2b4729172b27197807480429792b6b296b1a490849072b9629271407142a08490b9809780b4807480b870b27084ba74bab0a8b29691a49084718390729271405184a054a08490b980b480b87081702170a940b0a8728582538053705391729072927190714051a941803184a054a08170325090a870a57285a87591a47183a753825381539172405154a082a032a0a350a250a15021505130 box11986_12_gram36_run0_eq (run_from_eq row11986Orientation.signs 32 14 0x917474b2b4729172b27197807480429792b6b296b1a490849072b9629271407142a08490b9809780b4807480b870b27084ba74bab0a8b29691a49084718390729271405184a054a08490b980b480b87081702170a940b0a872858253 box11986_12_gram36_run32_eq (box11986_12_gram36_run64_eq))

def box11986_12_gram36 : Tree 12 := .close 78 0x917474b2b4729172b27197807480429792b6b296b1a490849072b9629271407142a08490b9809780b4807480b870b27084ba74bab0a8b29691a49084718390729271405184a054a08490b980b480b87081702170a940b0a8728582538053705391729072927190714051a941803184a054a08170325090a870a57285a87591a47183a753825381539172405154a082a032a0a350a250a15021505130
private theorem box11986_12_gram36_checked : box11986_12_gram36.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram35_left = true :=
  Tree.checkToFrom_close_eq box11986_12_gram36_run (by decide +kernel)

private def box11986_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram35_right.bind (run row11986Orientation.signs 30 0xb296907292719071b97091729072927190712170728591722170b0a882a580a570a5a8757183a753825381537053927132a051a021a0a350a2505130))).map Grid.toRows)
private def box11986_12_gram37_run0 : Option (Grid 12) := box11986_12_gram37_run0Rows.map Grid.ofRows
private theorem box11986_12_gram37_run0_eq : (box11986_12_gram35_right.bind (run row11986Orientation.signs 30 0xb296907292719071b97091729072927190712170728591722170b0a882a580a570a5a8757183a753825381537053927132a051a021a0a350a2505130)) = box11986_12_gram37_run0 := by decide +kernel

private theorem box11986_12_gram37_run : box11986_12_gram35_right.bind (run row11986Orientation.signs 30 0xb296907292719071b97091729072927190712170728591722170b0a882a580a570a5a8757183a753825381537053927132a051a021a0a350a2505130) = box11986_12_gram37_run0 :=
  box11986_12_gram37_run0_eq

private def box11986_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram37_run0 0 0 0 10 (109876101161875) false).map Grid.toRows)
private def box11986_12_gram37_left : Option (Grid 12) := box11986_12_gram37_leftRows.map Grid.ofRows
private theorem box11986_12_gram37_left_eq : splitChild? row11986Orientation.signs box11986_12_gram37_run0 0 0 0 10 (109876101161875) false = box11986_12_gram37_left := by decide +kernel

private def box11986_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram37_run0 0 0 0 10 (109876101161875) true).map Grid.toRows)
private def box11986_12_gram37_right : Option (Grid 12) := box11986_12_gram37_rightRows.map Grid.ofRows
private theorem box11986_12_gram37_right_eq : splitChild? row11986Orientation.signs box11986_12_gram37_run0 0 0 0 10 (109876101161875) true = box11986_12_gram37_right := by decide +kernel

private def box11986_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram37_left.bind (run row11986Orientation.signs 29 0x83a7a875a375a7b2b2967285b962927182a0b970b2702170b0a882a580a570a57285a87591a47183a7538253815382a032a051a0a350a250a130))).map Grid.toRows)
private def box11986_12_gram38_run0 : Option (Grid 12) := box11986_12_gram38_run0Rows.map Grid.ofRows
private theorem box11986_12_gram38_run0_eq : (box11986_12_gram37_left.bind (run row11986Orientation.signs 29 0x83a7a875a375a7b2b2967285b962927182a0b970b2702170b0a882a580a570a57285a87591a47183a7538253815382a032a051a0a350a250a130)) = box11986_12_gram38_run0 := by decide +kernel

private theorem box11986_12_gram38_run : box11986_12_gram37_left.bind (run row11986Orientation.signs 29 0x83a7a875a375a7b2b2967285b962927182a0b970b2702170b0a882a580a570a57285a87591a47183a7538253815382a032a051a0a350a250a130) = box11986_12_gram38_run0 :=
  box11986_12_gram38_run0_eq

def box11986_12_gram38 : Tree 12 := .close 29 0x83a7a875a375a7b2b2967285b962927182a0b970b2702170b0a882a580a570a57285a87591a47183a7538253815382a032a051a0a350a250a130
private theorem box11986_12_gram38_checked : box11986_12_gram38.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box11986_12_gram38_run (by decide +kernel)

private def box11986_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram37_right.bind (run row11986Orientation.signs 32 0xa194a980a13080a5a875a375a7b2b296b9629271b970b270b2969172b0729072b962927121a0b970b270b296a154b07254a0b970b296b0729072927190714071b97074bab296b4729172b07242a0b970b47074bab2967453b07290729271b480b9702170b296728574838453907240a192719071435184a054a082a0b9704310b0a882a542a580a57285a87591a4a1547183a753815340a154a082a051a0a350a250a130))).map Grid.toRows)
private def box11986_12_gram39_run0 : Option (Grid 12) := box11986_12_gram39_run0Rows.map Grid.ofRows
private theorem box11986_12_gram39_run0_eq : (box11986_12_gram37_right.bind (run row11986Orientation.signs 32 0xa194a980a13080a5a875a375a7b2b296b9629271b970b270b2969172b0729072b962927121a0b970b270b296a154b07254a0b970b296b0729072927190714071b97074bab296b4729172b07242a0b970b47074bab2967453b07290729271b480b9702170b296728574838453907240a192719071435184a054a082a0b9704310b0a882a542a580a57285a87591a4a1547183a753815340a154a082a051a0a350a250a130)) = box11986_12_gram39_run0 := by decide +kernel

private def box11986_12_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram39_run0.bind (run row11986Orientation.signs 32 0xa194a980a13080a5a875a375a7b2b296b9629271b970b270b2969172b0729072b962927121a0b970b270b296a154b07254a0b970b296b0729072927190714071b97074bab296b4729172b07242a0b970b47074bab2967453b07290729271b480b9702170))).map Grid.toRows)
private def box11986_12_gram39_run32 : Option (Grid 12) := box11986_12_gram39_run32Rows.map Grid.ofRows
private theorem box11986_12_gram39_run32_eq : (box11986_12_gram39_run0.bind (run row11986Orientation.signs 32 0xa194a980a13080a5a875a375a7b2b296b9629271b970b270b2969172b0729072b962927121a0b970b270b296a154b07254a0b970b296b0729072927190714071b97074bab296b4729172b07242a0b970b47074bab2967453b07290729271b480b9702170)) = box11986_12_gram39_run32 := by decide +kernel

private def box11986_12_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram39_run32.bind (run row11986Orientation.signs 18 0xa194a980a13080a5a875a375a7b2b296b9629271b970b270b2969172b0729072b9629271))).map Grid.toRows)
private def box11986_12_gram39_run64 : Option (Grid 12) := box11986_12_gram39_run64Rows.map Grid.ofRows
private theorem box11986_12_gram39_run64_eq : (box11986_12_gram39_run32.bind (run row11986Orientation.signs 18 0xa194a980a13080a5a875a375a7b2b296b9629271b970b270b2969172b0729072b9629271)) = box11986_12_gram39_run64 := by decide +kernel

private theorem box11986_12_gram39_run : box11986_12_gram37_right.bind (run row11986Orientation.signs 82 0xa194a980a13080a5a875a375a7b2b296b9629271b970b270b2969172b0729072b962927121a0b970b270b296a154b07254a0b970b296b0729072927190714071b97074bab296b4729172b07242a0b970b47074bab2967453b07290729271b480b9702170b296728574838453907240a192719071435184a054a082a0b9704310b0a882a542a580a57285a87591a4a1547183a753815340a154a082a051a0a350a250a130) = box11986_12_gram39_run64 :=
  run_from_eq row11986Orientation.signs 32 50 0xa194a980a13080a5a875a375a7b2b296b9629271b970b270b2969172b0729072b962927121a0b970b270b296a154b07254a0b970b296b0729072927190714071b97074bab296b4729172b07242a0b970b47074bab2967453b07290729271b480b9702170b296728574838453907240a192719071435184a054a082a0b9704310b0a882a542a580a57285a87591a4a1547183a753815340a154a082a051a0a350a250a130 box11986_12_gram39_run0_eq (run_from_eq row11986Orientation.signs 32 18 0xa194a980a13080a5a875a375a7b2b296b9629271b970b270b2969172b0729072b962927121a0b970b270b296a154b07254a0b970b296b0729072927190714071b97074bab296b4729172b07242a0b970b47074bab2967453b07290729271b480b9702170 box11986_12_gram39_run32_eq (box11986_12_gram39_run64_eq))

def box11986_12_gram39 : Tree 12 := .close 82 0xa194a980a13080a5a875a375a7b2b296b9629271b970b270b2969172b0729072b962927121a0b970b270b296a154b07254a0b970b296b0729072927190714071b97074bab296b4729172b07242a0b970b47074bab2967453b07290729271b480b9702170b296728574838453907240a192719071435184a054a082a0b9704310b0a882a542a580a57285a87591a4a1547183a753815340a154a082a051a0a350a250a130
private theorem box11986_12_gram39_checked : box11986_12_gram39.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box11986_12_gram39_run (by decide +kernel)

def box11986_12_gram37 : Tree 12 := .split 30 0xb296907292719071b97091729072927190712170728591722170b0a882a580a570a5a8757183a753825381537053927132a051a021a0a350a2505130 0 10 (109876101161875) box11986_12_gram38 box11986_12_gram39
private theorem box11986_12_gram37_checked : box11986_12_gram37.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box11986_12_gram37_run box11986_12_gram37_left_eq box11986_12_gram37_right_eq box11986_12_gram38_checked box11986_12_gram39_checked

def box11986_12_gram35 : Tree 12 := .split 12 0xa98091a451a490719041a130a37591a440a1a780a130a310 0 5 (119486143036555) box11986_12_gram36 box11986_12_gram37
private theorem box11986_12_gram35_checked : box11986_12_gram35.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box11986_12_gram35_run box11986_12_gram35_left_eq box11986_12_gram35_right_eq box11986_12_gram36_checked box11986_12_gram37_checked

private def box11986_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram34_right.bind (run row11986Orientation.signs 2 0xa375a780))).map Grid.toRows)
private def box11986_12_gram40_run0 : Option (Grid 12) := box11986_12_gram40_run0Rows.map Grid.ofRows
private theorem box11986_12_gram40_run0_eq : (box11986_12_gram34_right.bind (run row11986Orientation.signs 2 0xa375a780)) = box11986_12_gram40_run0 := by decide +kernel

private theorem box11986_12_gram40_run : box11986_12_gram34_right.bind (run row11986Orientation.signs 2 0xa375a780) = box11986_12_gram40_run0 :=
  box11986_12_gram40_run0_eq

private def box11986_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram40_run0 0 0 0 5 (119486143036555) false).map Grid.toRows)
private def box11986_12_gram40_left : Option (Grid 12) := box11986_12_gram40_leftRows.map Grid.ofRows
private theorem box11986_12_gram40_left_eq : splitChild? row11986Orientation.signs box11986_12_gram40_run0 0 0 0 5 (119486143036555) false = box11986_12_gram40_left := by decide +kernel

private def box11986_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram40_run0 0 0 0 5 (119486143036555) true).map Grid.toRows)
private def box11986_12_gram40_right : Option (Grid 12) := box11986_12_gram40_rightRows.map Grid.ofRows
private theorem box11986_12_gram40_right_eq : splitChild? row11986Orientation.signs box11986_12_gram40_run0 0 0 0 5 (119486143036555) true = box11986_12_gram40_right := by decide +kernel

private def box11986_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram40_left.bind (run row11986Orientation.signs 19 0x40a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0))).map Grid.toRows)
private def box11986_12_gram41_run0 : Option (Grid 12) := box11986_12_gram41_run0Rows.map Grid.ofRows
private theorem box11986_12_gram41_run0_eq : (box11986_12_gram40_left.bind (run row11986Orientation.signs 19 0x40a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0)) = box11986_12_gram41_run0 := by decide +kernel

private theorem box11986_12_gram41_run : box11986_12_gram40_left.bind (run row11986Orientation.signs 19 0x40a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0) = box11986_12_gram41_run0 :=
  box11986_12_gram41_run0_eq

private def box11986_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram41_run0 0 0 0 10 (127824182755832) false).map Grid.toRows)
private def box11986_12_gram41_left : Option (Grid 12) := box11986_12_gram41_leftRows.map Grid.ofRows
private theorem box11986_12_gram41_left_eq : splitChild? row11986Orientation.signs box11986_12_gram41_run0 0 0 0 10 (127824182755832) false = box11986_12_gram41_left := by decide +kernel

private def box11986_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram41_run0 0 0 0 10 (127824182755832) true).map Grid.toRows)
private def box11986_12_gram41_right : Option (Grid 12) := box11986_12_gram41_rightRows.map Grid.ofRows
private theorem box11986_12_gram41_right_eq : splitChild? row11986Orientation.signs box11986_12_gram41_run0 0 0 0 10 (127824182755832) true = box11986_12_gram41_right := by decide +kernel

private def box11986_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram41_left.bind (run row11986Orientation.signs 3 0x304143a0a350))).map Grid.toRows)
private def box11986_12_gram42_run0 : Option (Grid 12) := box11986_12_gram42_run0Rows.map Grid.ofRows
private theorem box11986_12_gram42_run0_eq : (box11986_12_gram41_left.bind (run row11986Orientation.signs 3 0x304143a0a350)) = box11986_12_gram42_run0 := by decide +kernel

private theorem box11986_12_gram42_run : box11986_12_gram41_left.bind (run row11986Orientation.signs 3 0x304143a0a350) = box11986_12_gram42_run0 :=
  box11986_12_gram42_run0_eq

def box11986_12_gram42 : Tree 12 := .close 3 0x304143a0a350
private theorem box11986_12_gram42_checked : box11986_12_gram42.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram41_left = true :=
  Tree.checkToFrom_close_eq box11986_12_gram42_run (by decide +kernel)

private def box11986_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram41_right.bind (run row11986Orientation.signs 18 0xa530a350a310a15454a051a040a5a154403154a051a0431040a5a154403154a051a04310))).map Grid.toRows)
private def box11986_12_gram43_run0 : Option (Grid 12) := box11986_12_gram43_run0Rows.map Grid.ofRows
private theorem box11986_12_gram43_run0_eq : (box11986_12_gram41_right.bind (run row11986Orientation.signs 18 0xa530a350a310a15454a051a040a5a154403154a051a0431040a5a154403154a051a04310)) = box11986_12_gram43_run0 := by decide +kernel

private theorem box11986_12_gram43_run : box11986_12_gram41_right.bind (run row11986Orientation.signs 18 0xa530a350a310a15454a051a040a5a154403154a051a0431040a5a154403154a051a04310) = box11986_12_gram43_run0 :=
  box11986_12_gram43_run0_eq

def box11986_12_gram43 : Tree 12 := .close 18 0xa530a350a310a15454a051a040a5a154403154a051a0431040a5a154403154a051a04310
private theorem box11986_12_gram43_checked : box11986_12_gram43.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram41_right = true :=
  Tree.checkToFrom_close_eq box11986_12_gram43_run (by decide +kernel)

def box11986_12_gram41 : Tree 12 := .split 19 0x40a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0 0 10 (127824182755832) box11986_12_gram42 box11986_12_gram43
private theorem box11986_12_gram41_checked : box11986_12_gram41.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram40_left = true :=
  Tree.checkToFrom_split_eq box11986_12_gram41_run box11986_12_gram41_left_eq box11986_12_gram41_right_eq box11986_12_gram42_checked box11986_12_gram43_checked

private def box11986_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram40_right.bind (run row11986Orientation.signs 3 0x817070535130))).map Grid.toRows)
private def box11986_12_gram44_run0 : Option (Grid 12) := box11986_12_gram44_run0Rows.map Grid.ofRows
private theorem box11986_12_gram44_run0_eq : (box11986_12_gram40_right.bind (run row11986Orientation.signs 3 0x817070535130)) = box11986_12_gram44_run0 := by decide +kernel

private theorem box11986_12_gram44_run : box11986_12_gram40_right.bind (run row11986Orientation.signs 3 0x817070535130) = box11986_12_gram44_run0 :=
  box11986_12_gram44_run0_eq

private def box11986_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram44_run0 0 0 0 10 (127824182755832) false).map Grid.toRows)
private def box11986_12_gram44_left : Option (Grid 12) := box11986_12_gram44_leftRows.map Grid.ofRows
private theorem box11986_12_gram44_left_eq : splitChild? row11986Orientation.signs box11986_12_gram44_run0 0 0 0 10 (127824182755832) false = box11986_12_gram44_left := by decide +kernel

private def box11986_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram44_run0 0 0 0 10 (127824182755832) true).map Grid.toRows)
private def box11986_12_gram44_right : Option (Grid 12) := box11986_12_gram44_rightRows.map Grid.ofRows
private theorem box11986_12_gram44_right_eq : splitChild? row11986Orientation.signs box11986_12_gram44_run0 0 0 0 10 (127824182755832) true = box11986_12_gram44_right := by decide +kernel

private def box11986_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram44_left.bind (run row11986Orientation.signs 32 0x74ba51747183a7537453815340714351a31074ba5174a1547183a75374538153435154a0a31040a5a875b1a45174a15474534071435154a074ba6497a7534071a31074baa154a753b47254a0b47074534071435154a042a07480a31074bab29640a57285a154a75384534071435154a0b480b97074bab0a84071b480a31074baa875a1547483a7538453907240a19071435154a082a0b480a310b0a840a5a875a154a75384539172907240a19271435184a054a021a0a310431040a57285a15454a082a082a542a591a47183815340a151a0a250a130))).map Grid.toRows)
private def box11986_12_gram45_run0 : Option (Grid 12) := box11986_12_gram45_run0Rows.map Grid.ofRows
private theorem box11986_12_gram45_run0_eq : (box11986_12_gram44_left.bind (run row11986Orientation.signs 32 0x74ba51747183a7537453815340714351a31074ba5174a1547183a75374538153435154a0a31040a5a875b1a45174a15474534071435154a074ba6497a7534071a31074baa154a753b47254a0b47074534071435154a042a07480a31074bab29640a57285a154a75384534071435154a0b480b97074bab0a84071b480a31074baa875a1547483a7538453907240a19071435154a082a0b480a310b0a840a5a875a154a75384539172907240a19271435184a054a021a0a310431040a57285a15454a082a082a542a591a47183815340a151a0a250a130)) = box11986_12_gram45_run0 := by decide +kernel

private def box11986_12_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram45_run0.bind (run row11986Orientation.signs 32 0x74ba51747183a7537453815340714351a31074ba5174a1547183a75374538153435154a0a31040a5a875b1a45174a15474534071435154a074ba6497a7534071a31074baa154a753b47254a0b47074534071435154a042a07480a31074bab29640a57285a154a75384534071435154a0b480b97074bab0a84071b480a31074baa875a1547483a7538453907240a19071435154a082a0))).map Grid.toRows)
private def box11986_12_gram45_run32 : Option (Grid 12) := box11986_12_gram45_run32Rows.map Grid.ofRows
private theorem box11986_12_gram45_run32_eq : (box11986_12_gram45_run0.bind (run row11986Orientation.signs 32 0x74ba51747183a7537453815340714351a31074ba5174a1547183a75374538153435154a0a31040a5a875b1a45174a15474534071435154a074ba6497a7534071a31074baa154a753b47254a0b47074534071435154a042a07480a31074bab29640a57285a154a75384534071435154a0b480b97074bab0a84071b480a31074baa875a1547483a7538453907240a19071435154a082a0)) = box11986_12_gram45_run32 := by decide +kernel

private def box11986_12_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram45_run32.bind (run row11986Orientation.signs 32 0x74ba51747183a7537453815340714351a31074ba5174a1547183a75374538153435154a0a31040a5a875b1a45174a15474534071435154a074ba6497a7534071a31074baa154a753b47254a0b47074534071435154a0))).map Grid.toRows)
private def box11986_12_gram45_run64 : Option (Grid 12) := box11986_12_gram45_run64Rows.map Grid.ofRows
private theorem box11986_12_gram45_run64_eq : (box11986_12_gram45_run32.bind (run row11986Orientation.signs 32 0x74ba51747183a7537453815340714351a31074ba5174a1547183a75374538153435154a0a31040a5a875b1a45174a15474534071435154a074ba6497a7534071a31074baa154a753b47254a0b47074534071435154a0)) = box11986_12_gram45_run64 := by decide +kernel

private def box11986_12_gram45_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram45_run64.bind (run row11986Orientation.signs 11 0x74ba51747183a7537453815340714351a31074ba5174))).map Grid.toRows)
private def box11986_12_gram45_run96 : Option (Grid 12) := box11986_12_gram45_run96Rows.map Grid.ofRows
private theorem box11986_12_gram45_run96_eq : (box11986_12_gram45_run64.bind (run row11986Orientation.signs 11 0x74ba51747183a7537453815340714351a31074ba5174)) = box11986_12_gram45_run96 := by decide +kernel

private theorem box11986_12_gram45_run : box11986_12_gram44_left.bind (run row11986Orientation.signs 107 0x74ba51747183a7537453815340714351a31074ba5174a1547183a75374538153435154a0a31040a5a875b1a45174a15474534071435154a074ba6497a7534071a31074baa154a753b47254a0b47074534071435154a042a07480a31074bab29640a57285a154a75384534071435154a0b480b97074bab0a84071b480a31074baa875a1547483a7538453907240a19071435154a082a0b480a310b0a840a5a875a154a75384539172907240a19271435184a054a021a0a310431040a57285a15454a082a082a542a591a47183815340a151a0a250a130) = box11986_12_gram45_run96 :=
  run_from_eq row11986Orientation.signs 32 75 0x74ba51747183a7537453815340714351a31074ba5174a1547183a75374538153435154a0a31040a5a875b1a45174a15474534071435154a074ba6497a7534071a31074baa154a753b47254a0b47074534071435154a042a07480a31074bab29640a57285a154a75384534071435154a0b480b97074bab0a84071b480a31074baa875a1547483a7538453907240a19071435154a082a0b480a310b0a840a5a875a154a75384539172907240a19271435184a054a021a0a310431040a57285a15454a082a082a542a591a47183815340a151a0a250a130 box11986_12_gram45_run0_eq (run_from_eq row11986Orientation.signs 32 43 0x74ba51747183a7537453815340714351a31074ba5174a1547183a75374538153435154a0a31040a5a875b1a45174a15474534071435154a074ba6497a7534071a31074baa154a753b47254a0b47074534071435154a042a07480a31074bab29640a57285a154a75384534071435154a0b480b97074bab0a84071b480a31074baa875a1547483a7538453907240a19071435154a082a0 box11986_12_gram45_run32_eq (run_from_eq row11986Orientation.signs 32 11 0x74ba51747183a7537453815340714351a31074ba5174a1547183a75374538153435154a0a31040a5a875b1a45174a15474534071435154a074ba6497a7534071a31074baa154a753b47254a0b47074534071435154a0 box11986_12_gram45_run64_eq (box11986_12_gram45_run96_eq)))

private def box11986_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram45_run96 0 0 0 5 (127707625400597) false).map Grid.toRows)
private def box11986_12_gram45_left : Option (Grid 12) := box11986_12_gram45_leftRows.map Grid.ofRows
private theorem box11986_12_gram45_left_eq : splitChild? row11986Orientation.signs box11986_12_gram45_run96 0 0 0 5 (127707625400597) false = box11986_12_gram45_left := by decide +kernel

private def box11986_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram45_run96 0 0 0 5 (127707625400597) true).map Grid.toRows)
private def box11986_12_gram45_right : Option (Grid 12) := box11986_12_gram45_rightRows.map Grid.ofRows
private theorem box11986_12_gram45_right_eq : splitChild? row11986Orientation.signs box11986_12_gram45_run96 0 0 0 5 (127707625400597) true = box11986_12_gram45_right := by decide +kernel

private def box11986_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram45_left.bind (run row11986Orientation.signs 32 0xa375a7b2a310b2967285a154b962b271927154a082a051a021a0b970b0a8b29640a57285a875b1a49174a1547183a75381539172907292719071407154a082a051a021a0b970b470a31082a570a540a57285a87591745174a154718374538153917292714071435154a082a021a0a2505130))).map Grid.toRows)
private def box11986_12_gram46_run0 : Option (Grid 12) := box11986_12_gram46_run0Rows.map Grid.ofRows
private theorem box11986_12_gram46_run0_eq : (box11986_12_gram45_left.bind (run row11986Orientation.signs 32 0xa375a7b2a310b2967285a154b962b271927154a082a051a021a0b970b0a8b29640a57285a875b1a49174a1547183a75381539172907292719071407154a082a051a021a0b970b470a31082a570a540a57285a87591745174a154718374538153917292714071435154a082a021a0a2505130)) = box11986_12_gram46_run0 := by decide +kernel

private def box11986_12_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram46_run0.bind (run row11986Orientation.signs 25 0xa375a7b2a310b2967285a154b962b271927154a082a051a021a0b970b0a8b29640a57285a875b1a49174a1547183a7538153))).map Grid.toRows)
private def box11986_12_gram46_run32 : Option (Grid 12) := box11986_12_gram46_run32Rows.map Grid.ofRows
private theorem box11986_12_gram46_run32_eq : (box11986_12_gram46_run0.bind (run row11986Orientation.signs 25 0xa375a7b2a310b2967285a154b962b271927154a082a051a021a0b970b0a8b29640a57285a875b1a49174a1547183a7538153)) = box11986_12_gram46_run32 := by decide +kernel

private theorem box11986_12_gram46_run : box11986_12_gram45_left.bind (run row11986Orientation.signs 57 0xa375a7b2a310b2967285a154b962b271927154a082a051a021a0b970b0a8b29640a57285a875b1a49174a1547183a75381539172907292719071407154a082a051a021a0b970b470a31082a570a540a57285a87591745174a154718374538153917292714071435154a082a021a0a2505130) = box11986_12_gram46_run32 :=
  run_from_eq row11986Orientation.signs 32 25 0xa375a7b2a310b2967285a154b962b271927154a082a051a021a0b970b0a8b29640a57285a875b1a49174a1547183a75381539172907292719071407154a082a051a021a0b970b470a31082a570a540a57285a87591745174a154718374538153917292714071435154a082a021a0a2505130 box11986_12_gram46_run0_eq (box11986_12_gram46_run32_eq)

def box11986_12_gram46 : Tree 12 := .close 57 0xa375a7b2a310b2967285a154b962b271927154a082a051a021a0b970b0a8b29640a57285a875b1a49174a1547183a75381539172907292719071407154a082a051a021a0b970b470a31082a570a540a57285a87591745174a154718374538153917292714071435154a082a021a0a2505130
private theorem box11986_12_gram46_checked : box11986_12_gram46.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram45_left = true :=
  Tree.checkToFrom_close_eq box11986_12_gram46_run (by decide +kernel)

private def box11986_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram45_right.bind (run row11986Orientation.signs 32 0x916464b261b2b4726472b172917276b172b1b271427161702170612074ba649742977285b1a461949174a154b4a354a37183a753745382538153705376b2b3a2b472b372b172605274514351a350a250325021505130))).map Grid.toRows)
private def box11986_12_gram47_run0 : Option (Grid 12) := box11986_12_gram47_run0Rows.map Grid.ofRows
private theorem box11986_12_gram47_run0_eq : (box11986_12_gram45_right.bind (run row11986Orientation.signs 32 0x916464b261b2b4726472b172917276b172b1b271427161702170612074ba649742977285b1a461949174a154b4a354a37183a753745382538153705376b2b3a2b472b372b172605274514351a350a250325021505130)) = box11986_12_gram47_run0 := by decide +kernel

private def box11986_12_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram47_run0.bind (run row11986Orientation.signs 11 0x916464b261b2b4726472b172917276b172b1b2714271))).map Grid.toRows)
private def box11986_12_gram47_run32 : Option (Grid 12) := box11986_12_gram47_run32Rows.map Grid.ofRows
private theorem box11986_12_gram47_run32_eq : (box11986_12_gram47_run0.bind (run row11986Orientation.signs 11 0x916464b261b2b4726472b172917276b172b1b2714271)) = box11986_12_gram47_run32 := by decide +kernel

private theorem box11986_12_gram47_run : box11986_12_gram45_right.bind (run row11986Orientation.signs 43 0x916464b261b2b4726472b172917276b172b1b271427161702170612074ba649742977285b1a461949174a154b4a354a37183a753745382538153705376b2b3a2b472b372b172605274514351a350a250325021505130) = box11986_12_gram47_run32 :=
  run_from_eq row11986Orientation.signs 32 11 0x916464b261b2b4726472b172917276b172b1b271427161702170612074ba649742977285b1a461949174a154b4a354a37183a753745382538153705376b2b3a2b472b372b172605274514351a350a250325021505130 box11986_12_gram47_run0_eq (box11986_12_gram47_run32_eq)

def box11986_12_gram47 : Tree 12 := .close 43 0x916464b261b2b4726472b172917276b172b1b271427161702170612074ba649742977285b1a461949174a154b4a354a37183a753745382538153705376b2b3a2b472b372b172605274514351a350a250325021505130
private theorem box11986_12_gram47_checked : box11986_12_gram47.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram45_right = true :=
  Tree.checkToFrom_close_eq box11986_12_gram47_run (by decide +kernel)

def box11986_12_gram45 : Tree 12 := .split 107 0x74ba51747183a7537453815340714351a31074ba5174a1547183a75374538153435154a0a31040a5a875b1a45174a15474534071435154a074ba6497a7534071a31074baa154a753b47254a0b47074534071435154a042a07480a31074bab29640a57285a154a75384534071435154a0b480b97074bab0a84071b480a31074baa875a1547483a7538453907240a19071435154a082a0b480a310b0a840a5a875a154a75384539172907240a19271435184a054a021a0a310431040a57285a15454a082a082a542a591a47183815340a151a0a250a130 0 5 (127707625400597) box11986_12_gram46 box11986_12_gram47
private theorem box11986_12_gram45_checked : box11986_12_gram45.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram44_left = true :=
  Tree.checkToFrom_split_eq box11986_12_gram45_run box11986_12_gram45_left_eq box11986_12_gram45_right_eq box11986_12_gram46_checked box11986_12_gram47_checked

private def box11986_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram44_right.bind (run row11986Orientation.signs 32 0x74ba40a5a154a753407154a0b470a31074ba40a5a1547453b4724071435154a042a074bab470407174bab29640a57285b47074bab0a86497a875a753745392714351403154a082a021a0b480b9707410a310b0a840a5a875a1547483a75384539172907290714351403184a054a040a572854351403154a082a09172907292714351403154a04351403154a021a0a310431040a5a15454a082a542a591a440a151a0a250a130))).map Grid.toRows)
private def box11986_12_gram48_run0 : Option (Grid 12) := box11986_12_gram48_run0Rows.map Grid.ofRows
private theorem box11986_12_gram48_run0_eq : (box11986_12_gram44_right.bind (run row11986Orientation.signs 32 0x74ba40a5a154a753407154a0b470a31074ba40a5a1547453b4724071435154a042a074bab470407174bab29640a57285b47074bab0a86497a875a753745392714351403154a082a021a0b480b9707410a310b0a840a5a875a1547483a75384539172907290714351403184a054a040a572854351403154a082a09172907292714351403154a04351403154a021a0a310431040a5a15454a082a542a591a440a151a0a250a130)) = box11986_12_gram48_run0 := by decide +kernel

private def box11986_12_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram48_run0.bind (run row11986Orientation.signs 32 0x74ba40a5a154a753407154a0b470a31074ba40a5a1547453b4724071435154a042a074bab470407174bab29640a57285b47074bab0a86497a875a753745392714351403154a082a021a0b480b9707410a310b0a840a5a875a1547483a7538453917290729071))).map Grid.toRows)
private def box11986_12_gram48_run32 : Option (Grid 12) := box11986_12_gram48_run32Rows.map Grid.ofRows
private theorem box11986_12_gram48_run32_eq : (box11986_12_gram48_run0.bind (run row11986Orientation.signs 32 0x74ba40a5a154a753407154a0b470a31074ba40a5a1547453b4724071435154a042a074bab470407174bab29640a57285b47074bab0a86497a875a753745392714351403154a082a021a0b480b9707410a310b0a840a5a875a1547483a7538453917290729071)) = box11986_12_gram48_run32 := by decide +kernel

private def box11986_12_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram48_run32.bind (run row11986Orientation.signs 19 0x74ba40a5a154a753407154a0b470a31074ba40a5a1547453b4724071435154a042a074bab470))).map Grid.toRows)
private def box11986_12_gram48_run64 : Option (Grid 12) := box11986_12_gram48_run64Rows.map Grid.ofRows
private theorem box11986_12_gram48_run64_eq : (box11986_12_gram48_run32.bind (run row11986Orientation.signs 19 0x74ba40a5a154a753407154a0b470a31074ba40a5a1547453b4724071435154a042a074bab470)) = box11986_12_gram48_run64 := by decide +kernel

private theorem box11986_12_gram48_run : box11986_12_gram44_right.bind (run row11986Orientation.signs 83 0x74ba40a5a154a753407154a0b470a31074ba40a5a1547453b4724071435154a042a074bab470407174bab29640a57285b47074bab0a86497a875a753745392714351403154a082a021a0b480b9707410a310b0a840a5a875a1547483a75384539172907290714351403184a054a040a572854351403154a082a09172907292714351403154a04351403154a021a0a310431040a5a15454a082a542a591a440a151a0a250a130) = box11986_12_gram48_run64 :=
  run_from_eq row11986Orientation.signs 32 51 0x74ba40a5a154a753407154a0b470a31074ba40a5a1547453b4724071435154a042a074bab470407174bab29640a57285b47074bab0a86497a875a753745392714351403154a082a021a0b480b9707410a310b0a840a5a875a1547483a75384539172907290714351403184a054a040a572854351403154a082a09172907292714351403154a04351403154a021a0a310431040a5a15454a082a542a591a440a151a0a250a130 box11986_12_gram48_run0_eq (run_from_eq row11986Orientation.signs 32 19 0x74ba40a5a154a753407154a0b470a31074ba40a5a1547453b4724071435154a042a074bab470407174bab29640a57285b47074bab0a86497a875a753745392714351403154a082a021a0b480b9707410a310b0a840a5a875a1547483a7538453917290729071 box11986_12_gram48_run32_eq (box11986_12_gram48_run64_eq))

private def box11986_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram48_run64 0 0 0 5 (127707625400597) false).map Grid.toRows)
private def box11986_12_gram48_left : Option (Grid 12) := box11986_12_gram48_leftRows.map Grid.ofRows
private theorem box11986_12_gram48_left_eq : splitChild? row11986Orientation.signs box11986_12_gram48_run64 0 0 0 5 (127707625400597) false = box11986_12_gram48_left := by decide +kernel

private def box11986_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram48_run64 0 0 0 5 (127707625400597) true).map Grid.toRows)
private def box11986_12_gram48_right : Option (Grid 12) := box11986_12_gram48_rightRows.map Grid.ofRows
private theorem box11986_12_gram48_right_eq : splitChild? row11986Orientation.signs box11986_12_gram48_run64 0 0 0 5 (127707625400597) true = box11986_12_gram48_right := by decide +kernel

private def box11986_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram48_left.bind (run row11986Orientation.signs 32 0x619491747183815374b264b261b26492b4726472b17291726172b14272b1b2719271b421742142a021a064706170429792b6b29640a57285b1a45174a15471837453815376b260b2b472b172b962b27192714071435154a082a042a051a021a0b97074bab0a8b29640a57285a8754375b1a491745174a1547183a75374538153b47291729072b962b27192719071407154a082a042a051a021a0b970a310431074bab0a8b29640a57285a875b1a45174a1547183a753745381539172907292719071407154a082a051a021a0b970b4706120a310431074bab0a882a542a540a57285a8755174a154a75374539172907292719071407154a082a051a021a0b470a250a3104310))).map Grid.toRows)
private def box11986_12_gram49_run0 : Option (Grid 12) := box11986_12_gram49_run0Rows.map Grid.ofRows
private theorem box11986_12_gram49_run0_eq : (box11986_12_gram48_left.bind (run row11986Orientation.signs 32 0x619491747183815374b264b261b26492b4726472b17291726172b14272b1b2719271b421742142a021a064706170429792b6b29640a57285b1a45174a15471837453815376b260b2b472b172b962b27192714071435154a082a042a051a021a0b97074bab0a8b29640a57285a8754375b1a491745174a1547183a75374538153b47291729072b962b27192719071407154a082a042a051a021a0b970a310431074bab0a8b29640a57285a875b1a45174a1547183a753745381539172907292719071407154a082a051a021a0b970b4706120a310431074bab0a882a542a540a57285a8755174a154a75374539172907292719071407154a082a051a021a0b470a250a3104310)) = box11986_12_gram49_run0 := by decide +kernel

private def box11986_12_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram49_run0.bind (run row11986Orientation.signs 32 0x619491747183815374b264b261b26492b4726472b17291726172b14272b1b2719271b421742142a021a064706170429792b6b29640a57285b1a45174a15471837453815376b260b2b472b172b962b27192714071435154a082a042a051a021a0b97074bab0a8b29640a57285a8754375b1a491745174a1547183a75374538153b47291729072b962b27192719071407154a082a042a051a021a0b970a310431074bab0a8b29640a57285a875b1a45174a1547183a753745381539172907292719071407154a0))).map Grid.toRows)
private def box11986_12_gram49_run32 : Option (Grid 12) := box11986_12_gram49_run32Rows.map Grid.ofRows
private theorem box11986_12_gram49_run32_eq : (box11986_12_gram49_run0.bind (run row11986Orientation.signs 32 0x619491747183815374b264b261b26492b4726472b17291726172b14272b1b2719271b421742142a021a064706170429792b6b29640a57285b1a45174a15471837453815376b260b2b472b172b962b27192714071435154a082a042a051a021a0b97074bab0a8b29640a57285a8754375b1a491745174a1547183a75374538153b47291729072b962b27192719071407154a082a042a051a021a0b970a310431074bab0a8b29640a57285a875b1a45174a1547183a753745381539172907292719071407154a0)) = box11986_12_gram49_run32 := by decide +kernel

private def box11986_12_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram49_run32.bind (run row11986Orientation.signs 32 0x619491747183815374b264b261b26492b4726472b17291726172b14272b1b2719271b421742142a021a064706170429792b6b29640a57285b1a45174a15471837453815376b260b2b472b172b962b27192714071435154a082a042a051a021a0b97074bab0a8b29640a57285a8754375b1a491745174a1547183a75374538153b47291729072))).map Grid.toRows)
private def box11986_12_gram49_run64 : Option (Grid 12) := box11986_12_gram49_run64Rows.map Grid.ofRows
private theorem box11986_12_gram49_run64_eq : (box11986_12_gram49_run32.bind (run row11986Orientation.signs 32 0x619491747183815374b264b261b26492b4726472b17291726172b14272b1b2719271b421742142a021a064706170429792b6b29640a57285b1a45174a15471837453815376b260b2b472b172b962b27192714071435154a082a042a051a021a0b97074bab0a8b29640a57285a8754375b1a491745174a1547183a75374538153b47291729072)) = box11986_12_gram49_run64 := by decide +kernel

private def box11986_12_gram49_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram49_run64.bind (run row11986Orientation.signs 32 0x619491747183815374b264b261b26492b4726472b17291726172b14272b1b2719271b421742142a021a064706170429792b6b29640a57285b1a45174a15471837453815376b2))).map Grid.toRows)
private def box11986_12_gram49_run96 : Option (Grid 12) := box11986_12_gram49_run96Rows.map Grid.ofRows
private theorem box11986_12_gram49_run96_eq : (box11986_12_gram49_run64.bind (run row11986Orientation.signs 32 0x619491747183815374b264b261b26492b4726472b17291726172b14272b1b2719271b421742142a021a064706170429792b6b29640a57285b1a45174a15471837453815376b2)) = box11986_12_gram49_run96 := by decide +kernel

private def box11986_12_gram49_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram49_run96.bind (run row11986Orientation.signs 3 0x619491747183))).map Grid.toRows)
private def box11986_12_gram49_run128 : Option (Grid 12) := box11986_12_gram49_run128Rows.map Grid.ofRows
private theorem box11986_12_gram49_run128_eq : (box11986_12_gram49_run96.bind (run row11986Orientation.signs 3 0x619491747183)) = box11986_12_gram49_run128 := by decide +kernel

private theorem box11986_12_gram49_run : box11986_12_gram48_left.bind (run row11986Orientation.signs 131 0x619491747183815374b264b261b26492b4726472b17291726172b14272b1b2719271b421742142a021a064706170429792b6b29640a57285b1a45174a15471837453815376b260b2b472b172b962b27192714071435154a082a042a051a021a0b97074bab0a8b29640a57285a8754375b1a491745174a1547183a75374538153b47291729072b962b27192719071407154a082a042a051a021a0b970a310431074bab0a8b29640a57285a875b1a45174a1547183a753745381539172907292719071407154a082a051a021a0b970b4706120a310431074bab0a882a542a540a57285a8755174a154a75374539172907292719071407154a082a051a021a0b470a250a3104310) = box11986_12_gram49_run128 :=
  run_from_eq row11986Orientation.signs 32 99 0x619491747183815374b264b261b26492b4726472b17291726172b14272b1b2719271b421742142a021a064706170429792b6b29640a57285b1a45174a15471837453815376b260b2b472b172b962b27192714071435154a082a042a051a021a0b97074bab0a8b29640a57285a8754375b1a491745174a1547183a75374538153b47291729072b962b27192719071407154a082a042a051a021a0b970a310431074bab0a8b29640a57285a875b1a45174a1547183a753745381539172907292719071407154a082a051a021a0b970b4706120a310431074bab0a882a542a540a57285a8755174a154a75374539172907292719071407154a082a051a021a0b470a250a3104310 box11986_12_gram49_run0_eq (run_from_eq row11986Orientation.signs 32 67 0x619491747183815374b264b261b26492b4726472b17291726172b14272b1b2719271b421742142a021a064706170429792b6b29640a57285b1a45174a15471837453815376b260b2b472b172b962b27192714071435154a082a042a051a021a0b97074bab0a8b29640a57285a8754375b1a491745174a1547183a75374538153b47291729072b962b27192719071407154a082a042a051a021a0b970a310431074bab0a8b29640a57285a875b1a45174a1547183a753745381539172907292719071407154a0 box11986_12_gram49_run32_eq (run_from_eq row11986Orientation.signs 32 35 0x619491747183815374b264b261b26492b4726472b17291726172b14272b1b2719271b421742142a021a064706170429792b6b29640a57285b1a45174a15471837453815376b260b2b472b172b962b27192714071435154a082a042a051a021a0b97074bab0a8b29640a57285a8754375b1a491745174a1547183a75374538153b47291729072 box11986_12_gram49_run64_eq (run_from_eq row11986Orientation.signs 32 3 0x619491747183815374b264b261b26492b4726472b17291726172b14272b1b2719271b421742142a021a064706170429792b6b29640a57285b1a45174a15471837453815376b2 box11986_12_gram49_run96_eq (box11986_12_gram49_run128_eq))))

def box11986_12_gram49 : Tree 12 := .close 131 0x619491747183815374b264b261b26492b4726472b17291726172b14272b1b2719271b421742142a021a064706170429792b6b29640a57285b1a45174a15471837453815376b260b2b472b172b962b27192714071435154a082a042a051a021a0b97074bab0a8b29640a57285a8754375b1a491745174a1547183a75374538153b47291729072b962b27192719071407154a082a042a051a021a0b970a310431074bab0a8b29640a57285a875b1a45174a1547183a753745381539172907292719071407154a082a051a021a0b970b4706120a310431074bab0a882a542a540a57285a8755174a154a75374539172907292719071407154a082a051a021a0b470a250a3104310
private theorem box11986_12_gram49_checked : box11986_12_gram49.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram48_left = true :=
  Tree.checkToFrom_close_eq box11986_12_gram49_run (by decide +kernel)

private def box11986_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram48_right.bind (run row11986Orientation.signs 32 0x6194917461b2b17291726172643276b1b27192714271435176b021a0b1706170612074ba63a8b0a84297b2967285a875b1a461949174a15454a37183a753745382538153805376b2637260529271435154a0b470a350a250325021505130))).map Grid.toRows)
private def box11986_12_gram50_run0 : Option (Grid 12) := box11986_12_gram50_run0Rows.map Grid.ofRows
private theorem box11986_12_gram50_run0_eq : (box11986_12_gram48_right.bind (run row11986Orientation.signs 32 0x6194917461b2b17291726172643276b1b27192714271435176b021a0b1706170612074ba63a8b0a84297b2967285a875b1a461949174a15454a37183a753745382538153805376b2637260529271435154a0b470a350a250325021505130)) = box11986_12_gram50_run0 := by decide +kernel

private def box11986_12_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram50_run0.bind (run row11986Orientation.signs 15 0x6194917461b2b17291726172643276b1b27192714271435176b021a0b170))).map Grid.toRows)
private def box11986_12_gram50_run32 : Option (Grid 12) := box11986_12_gram50_run32Rows.map Grid.ofRows
private theorem box11986_12_gram50_run32_eq : (box11986_12_gram50_run0.bind (run row11986Orientation.signs 15 0x6194917461b2b17291726172643276b1b27192714271435176b021a0b170)) = box11986_12_gram50_run32 := by decide +kernel

private theorem box11986_12_gram50_run : box11986_12_gram48_right.bind (run row11986Orientation.signs 47 0x6194917461b2b17291726172643276b1b27192714271435176b021a0b1706170612074ba63a8b0a84297b2967285a875b1a461949174a15454a37183a753745382538153805376b2637260529271435154a0b470a350a250325021505130) = box11986_12_gram50_run32 :=
  run_from_eq row11986Orientation.signs 32 15 0x6194917461b2b17291726172643276b1b27192714271435176b021a0b1706170612074ba63a8b0a84297b2967285a875b1a461949174a15454a37183a753745382538153805376b2637260529271435154a0b470a350a250325021505130 box11986_12_gram50_run0_eq (box11986_12_gram50_run32_eq)

def box11986_12_gram50 : Tree 12 := .close 47 0x6194917461b2b17291726172643276b1b27192714271435176b021a0b1706170612074ba63a8b0a84297b2967285a875b1a461949174a15454a37183a753745382538153805376b2637260529271435154a0b470a350a250325021505130
private theorem box11986_12_gram50_checked : box11986_12_gram50.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram48_right = true :=
  Tree.checkToFrom_close_eq box11986_12_gram50_run (by decide +kernel)

def box11986_12_gram48 : Tree 12 := .split 83 0x74ba40a5a154a753407154a0b470a31074ba40a5a1547453b4724071435154a042a074bab470407174bab29640a57285b47074bab0a86497a875a753745392714351403154a082a021a0b480b9707410a310b0a840a5a875a1547483a75384539172907290714351403184a054a040a572854351403154a082a09172907292714351403154a04351403154a021a0a310431040a5a15454a082a542a591a440a151a0a250a130 0 5 (127707625400597) box11986_12_gram49 box11986_12_gram50
private theorem box11986_12_gram48_checked : box11986_12_gram48.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram44_right = true :=
  Tree.checkToFrom_split_eq box11986_12_gram48_run box11986_12_gram48_left_eq box11986_12_gram48_right_eq box11986_12_gram49_checked box11986_12_gram50_checked

def box11986_12_gram44 : Tree 12 := .split 3 0x817070535130 0 10 (127824182755832) box11986_12_gram45 box11986_12_gram48
private theorem box11986_12_gram44_checked : box11986_12_gram44.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram40_right = true :=
  Tree.checkToFrom_split_eq box11986_12_gram44_run box11986_12_gram44_left_eq box11986_12_gram44_right_eq box11986_12_gram45_checked box11986_12_gram48_checked

def box11986_12_gram40 : Tree 12 := .split 2 0xa375a780 0 5 (119486143036555) box11986_12_gram41 box11986_12_gram44
private theorem box11986_12_gram40_checked : box11986_12_gram40.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram34_right = true :=
  Tree.checkToFrom_split_eq box11986_12_gram40_run box11986_12_gram40_left_eq box11986_12_gram40_right_eq box11986_12_gram41_checked box11986_12_gram44_checked

def box11986_12_gram34 : Tree 12 := .split 0 0x0 0 10 (118850141958854) box11986_12_gram35 box11986_12_gram40
private theorem box11986_12_gram34_checked : box11986_12_gram34.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram33_left = true :=
  Tree.checkToFrom_split_eq box11986_12_gram34_run box11986_12_gram34_left_eq box11986_12_gram34_right_eq box11986_12_gram35_checked box11986_12_gram40_checked

private def box11986_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram33_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_12_gram51_run0 : Option (Grid 12) := box11986_12_gram51_run0Rows.map Grid.ofRows
private theorem box11986_12_gram51_run0_eq : (box11986_12_gram33_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_12_gram51_run0 := by decide +kernel

private theorem box11986_12_gram51_run : box11986_12_gram33_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_12_gram51_run0 :=
  box11986_12_gram51_run0_eq

def box11986_12_gram51 : Tree 12 := .close 1 0x5130
private theorem box11986_12_gram51_checked : box11986_12_gram51.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box11986_12_gram51_run (by decide +kernel)

def box11986_12_gram33 : Tree 12 := .split 2 0xa130a310 0 5 (135929107764639) box11986_12_gram34 box11986_12_gram51
theorem box11986_12_gram33_checked : box11986_12_gram33.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box11986_12_gram33_run box11986_12_gram33_left_eq box11986_12_gram33_right_eq box11986_12_gram34_checked box11986_12_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
