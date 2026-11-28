module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box15.Bounds

/-! # Gram checks for row 11986 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11986_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_15_gram37_left.bind (run row11986Orientation.signs 8 0x904191a4a130a37540a1a780a130a310))).map Grid.toRows)
private def box11986_15_gram38_run0 : Option (Grid 12) := box11986_15_gram38_run0Rows.map Grid.ofRows
private theorem box11986_15_gram38_run0_eq : (box11986_15_gram37_left.bind (run row11986Orientation.signs 8 0x904191a4a130a37540a1a780a130a310)) = box11986_15_gram38_run0 := by decide +kernel

private theorem box11986_15_gram38_run : box11986_15_gram37_left.bind (run row11986Orientation.signs 8 0x904191a4a130a37540a1a780a130a310) = box11986_15_gram38_run0 :=
  box11986_15_gram38_run0_eq

private def box11986_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_15_gram38_run0 0 0 0 5 (132812140036813) false).map Grid.toRows)
private def box11986_15_gram38_left : Option (Grid 12) := box11986_15_gram38_leftRows.map Grid.ofRows
private theorem box11986_15_gram38_left_eq : splitChild? row11986Orientation.signs box11986_15_gram38_run0 0 0 0 5 (132812140036813) false = box11986_15_gram38_left := by decide +kernel

private def box11986_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_15_gram38_run0 0 0 0 5 (132812140036813) true).map Grid.toRows)
private def box11986_15_gram38_right : Option (Grid 12) := box11986_15_gram38_rightRows.map Grid.ofRows
private theorem box11986_15_gram38_right_eq : splitChild? row11986Orientation.signs box11986_15_gram38_run0 0 0 0 5 (132812140036813) true = box11986_15_gram38_right := by decide +kernel

private def box11986_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_15_gram38_left.bind (run row11986Orientation.signs 12 0x90719172927121707285825332a0a25382a570a532a0a250))).map Grid.toRows)
private def box11986_15_gram39_run0 : Option (Grid 12) := box11986_15_gram39_run0Rows.map Grid.ofRows
private theorem box11986_15_gram39_run0_eq : (box11986_15_gram38_left.bind (run row11986Orientation.signs 12 0x90719172927121707285825332a0a25382a570a532a0a250)) = box11986_15_gram39_run0 := by decide +kernel

private theorem box11986_15_gram39_run : box11986_15_gram38_left.bind (run row11986Orientation.signs 12 0x90719172927121707285825332a0a25382a570a532a0a250) = box11986_15_gram39_run0 :=
  box11986_15_gram39_run0_eq

private def box11986_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_15_gram39_run0 0 0 0 10 (86227456818331) false).map Grid.toRows)
private def box11986_15_gram39_left : Option (Grid 12) := box11986_15_gram39_leftRows.map Grid.ofRows
private theorem box11986_15_gram39_left_eq : splitChild? row11986Orientation.signs box11986_15_gram39_run0 0 0 0 10 (86227456818331) false = box11986_15_gram39_left := by decide +kernel

private def box11986_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_15_gram39_run0 0 0 0 10 (86227456818331) true).map Grid.toRows)
private def box11986_15_gram39_right : Option (Grid 12) := box11986_15_gram39_rightRows.map Grid.ofRows
private theorem box11986_15_gram39_right_eq : splitChild? row11986Orientation.signs box11986_15_gram39_run0 0 0 0 10 (86227456818331) true = box11986_15_gram39_right := by decide +kernel

private def box11986_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_15_gram39_left.bind (run row11986Orientation.signs 27 0xb276728580a37183a25382539172907132a08170217070a57285a87591a47183a753a2538253815340a132a051a0a980a350a250a130))).map Grid.toRows)
private def box11986_15_gram40_run0 : Option (Grid 12) := box11986_15_gram40_run0Rows.map Grid.ofRows
private theorem box11986_15_gram40_run0_eq : (box11986_15_gram39_left.bind (run row11986Orientation.signs 27 0xb276728580a37183a25382539172907132a08170217070a57285a87591a47183a753a2538253815340a132a051a0a980a350a250a130)) = box11986_15_gram40_run0 := by decide +kernel

private theorem box11986_15_gram40_run : box11986_15_gram39_left.bind (run row11986Orientation.signs 27 0xb276728580a37183a25382539172907132a08170217070a57285a87591a47183a753a2538253815340a132a051a0a980a350a250a130) = box11986_15_gram40_run0 :=
  box11986_15_gram40_run0_eq

private def box11986_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_15_gram40_run0 0 0 0 5 (117627336938131) false).map Grid.toRows)
private def box11986_15_gram40_left : Option (Grid 12) := box11986_15_gram40_leftRows.map Grid.ofRows
private theorem box11986_15_gram40_left_eq : splitChild? row11986Orientation.signs box11986_15_gram40_run0 0 0 0 5 (117627336938131) false = box11986_15_gram40_left := by decide +kernel

private def box11986_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_15_gram40_run0 0 0 0 5 (117627336938131) true).map Grid.toRows)
private def box11986_15_gram40_right : Option (Grid 12) := box11986_15_gram40_rightRows.map Grid.ofRows
private theorem box11986_15_gram40_right_eq : splitChild? row11986Orientation.signs box11986_15_gram40_run0 0 0 0 5 (117627336938131) true = box11986_15_gram40_right := by decide +kernel

private def box11986_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_15_gram40_left.bind (run row11986Orientation.signs 32 0xa0949072403143a0a9809780a875a375a7b2907292b6b296b9629271b9809780b2969184908471839271405154a08490b980b2708170217091849084705391729072927190714351405184a054a043a0b0a870a57285a8757183a753825381538053405154a0a350a250325021505130))).map Grid.toRows)
private def box11986_15_gram41_run0 : Option (Grid 12) := box11986_15_gram41_run0Rows.map Grid.ofRows
private theorem box11986_15_gram41_run0_eq : (box11986_15_gram40_left.bind (run row11986Orientation.signs 32 0xa0949072403143a0a9809780a875a375a7b2907292b6b296b9629271b9809780b2969184908471839271405154a08490b980b2708170217091849084705391729072927190714351405184a054a043a0b0a870a57285a8757183a753825381538053405154a0a350a250325021505130)) = box11986_15_gram41_run0 := by decide +kernel

private def box11986_15_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_15_gram41_run0.bind (run row11986Orientation.signs 24 0xa0949072403143a0a9809780a875a375a7b2907292b6b296b9629271b9809780b2969184908471839271405154a08490))).map Grid.toRows)
private def box11986_15_gram41_run32 : Option (Grid 12) := box11986_15_gram41_run32Rows.map Grid.ofRows
private theorem box11986_15_gram41_run32_eq : (box11986_15_gram41_run0.bind (run row11986Orientation.signs 24 0xa0949072403143a0a9809780a875a375a7b2907292b6b296b9629271b9809780b2969184908471839271405154a08490)) = box11986_15_gram41_run32 := by decide +kernel

private theorem box11986_15_gram41_run : box11986_15_gram40_left.bind (run row11986Orientation.signs 56 0xa0949072403143a0a9809780a875a375a7b2907292b6b296b9629271b9809780b2969184908471839271405154a08490b980b2708170217091849084705391729072927190714351405184a054a043a0b0a870a57285a8757183a753825381538053405154a0a350a250325021505130) = box11986_15_gram41_run32 :=
  run_from_eq row11986Orientation.signs 32 24 0xa0949072403143a0a9809780a875a375a7b2907292b6b296b9629271b9809780b2969184908471839271405154a08490b980b2708170217091849084705391729072927190714351405184a054a043a0b0a870a57285a8757183a753825381538053405154a0a350a250325021505130 box11986_15_gram41_run0_eq (box11986_15_gram41_run32_eq)

def box11986_15_gram41 : Tree 12 := .close 56 0xa0949072403143a0a9809780a875a375a7b2907292b6b296b9629271b9809780b2969184908471839271405154a08490b980b2708170217091849084705391729072927190714351405184a054a043a0b0a870a57285a8757183a753825381538053405154a0a350a250325021505130
private theorem box11986_15_gram41_checked : box11986_15_gram41.checkToFrom row11986Orientation.signs (fun _ => false) box11986_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box11986_15_gram41_run (by decide +kernel)

private def box11986_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_15_gram40_right.bind (run row11986Orientation.signs 32 0x504242714031432143a032a0217074ba42984098a2b7219792b6b2967285918454a37183845382539072b96292714071b451435184a074a043a032a051a0b980b870b270b1702170a250b130a130813074bab0a8b8a7b5a780a570a57285a87554a340a37183a753a25382538153a05370539172907290529271435154a043a032a051a09580a350a25021505130))).map Grid.toRows)
private def box11986_15_gram42_run0 : Option (Grid 12) := box11986_15_gram42_run0Rows.map Grid.ofRows
private theorem box11986_15_gram42_run0_eq : (box11986_15_gram40_right.bind (run row11986Orientation.signs 32 0x504242714031432143a032a0217074ba42984098a2b7219792b6b2967285918454a37183845382539072b96292714071b451435184a074a043a032a051a0b980b870b270b1702170a250b130a130813074bab0a8b8a7b5a780a570a57285a87554a340a37183a753a25382538153a05370539172907290529271435154a043a032a051a09580a350a25021505130)) = box11986_15_gram42_run0 := by decide +kernel

private def box11986_15_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_15_gram42_run0.bind (run row11986Orientation.signs 32 0x504242714031432143a032a0217074ba42984098a2b7219792b6b2967285918454a37183845382539072b96292714071b451435184a074a043a032a051a0b980b870b270b1702170a250b130a130))).map Grid.toRows)
private def box11986_15_gram42_run32 : Option (Grid 12) := box11986_15_gram42_run32Rows.map Grid.ofRows
private theorem box11986_15_gram42_run32_eq : (box11986_15_gram42_run0.bind (run row11986Orientation.signs 32 0x504242714031432143a032a0217074ba42984098a2b7219792b6b2967285918454a37183845382539072b96292714071b451435184a074a043a032a051a0b980b870b270b1702170a250b130a130)) = box11986_15_gram42_run32 := by decide +kernel

private def box11986_15_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_15_gram42_run32.bind (run row11986Orientation.signs 7 0x504242714031432143a032a02170))).map Grid.toRows)
private def box11986_15_gram42_run64 : Option (Grid 12) := box11986_15_gram42_run64Rows.map Grid.ofRows
private theorem box11986_15_gram42_run64_eq : (box11986_15_gram42_run32.bind (run row11986Orientation.signs 7 0x504242714031432143a032a02170)) = box11986_15_gram42_run64 := by decide +kernel

private theorem box11986_15_gram42_run : box11986_15_gram40_right.bind (run row11986Orientation.signs 71 0x504242714031432143a032a0217074ba42984098a2b7219792b6b2967285918454a37183845382539072b96292714071b451435184a074a043a032a051a0b980b870b270b1702170a250b130a130813074bab0a8b8a7b5a780a570a57285a87554a340a37183a753a25382538153a05370539172907290529271435154a043a032a051a09580a350a25021505130) = box11986_15_gram42_run64 :=
  run_from_eq row11986Orientation.signs 32 39 0x504242714031432143a032a0217074ba42984098a2b7219792b6b2967285918454a37183845382539072b96292714071b451435184a074a043a032a051a0b980b870b270b1702170a250b130a130813074bab0a8b8a7b5a780a570a57285a87554a340a37183a753a25382538153a05370539172907290529271435154a043a032a051a09580a350a25021505130 box11986_15_gram42_run0_eq (run_from_eq row11986Orientation.signs 32 7 0x504242714031432143a032a0217074ba42984098a2b7219792b6b2967285918454a37183845382539072b96292714071b451435184a074a043a032a051a0b980b870b270b1702170a250b130a130 box11986_15_gram42_run32_eq (box11986_15_gram42_run64_eq))

def box11986_15_gram42 : Tree 12 := .close 71 0x504242714031432143a032a0217074ba42984098a2b7219792b6b2967285918454a37183845382539072b96292714071b451435184a074a043a032a051a0b980b870b270b1702170a250b130a130813074bab0a8b8a7b5a780a570a57285a87554a340a37183a753a25382538153a05370539172907290529271435154a043a032a051a09580a350a25021505130
private theorem box11986_15_gram42_checked : box11986_15_gram42.checkToFrom row11986Orientation.signs (fun _ => false) box11986_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box11986_15_gram42_run (by decide +kernel)

def box11986_15_gram40 : Tree 12 := .split 27 0xb276728580a37183a25382539172907132a08170217070a57285a87591a47183a753a2538253815340a132a051a0a980a350a250a130 0 5 (117627336938131) box11986_15_gram41 box11986_15_gram42
private theorem box11986_15_gram40_checked : box11986_15_gram40.checkToFrom row11986Orientation.signs (fun _ => false) box11986_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box11986_15_gram40_run box11986_15_gram40_left_eq box11986_15_gram40_right_eq box11986_15_gram41_checked box11986_15_gram42_checked

private def box11986_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_15_gram39_right.bind (run row11986Orientation.signs 4 0xa98091a451a0a130))).map Grid.toRows)
private def box11986_15_gram43_run0 : Option (Grid 12) := box11986_15_gram43_run0Rows.map Grid.ofRows
private theorem box11986_15_gram43_run0_eq : (box11986_15_gram39_right.bind (run row11986Orientation.signs 4 0xa98091a451a0a130)) = box11986_15_gram43_run0 := by decide +kernel

private theorem box11986_15_gram43_run : box11986_15_gram39_right.bind (run row11986Orientation.signs 4 0xa98091a451a0a130) = box11986_15_gram43_run0 :=
  box11986_15_gram43_run0_eq

private def box11986_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_15_gram43_run0 0 0 0 5 (117627336938131) false).map Grid.toRows)
private def box11986_15_gram43_left : Option (Grid 12) := box11986_15_gram43_leftRows.map Grid.ofRows
private theorem box11986_15_gram43_left_eq : splitChild? row11986Orientation.signs box11986_15_gram43_run0 0 0 0 5 (117627336938131) false = box11986_15_gram43_left := by decide +kernel

private def box11986_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_15_gram43_run0 0 0 0 5 (117627336938131) true).map Grid.toRows)
private def box11986_15_gram43_right : Option (Grid 12) := box11986_15_gram43_rightRows.map Grid.ofRows
private theorem box11986_15_gram43_right_eq : splitChild? row11986Orientation.signs box11986_15_gram43_run0 0 0 0 5 (117627336938131) true = box11986_15_gram43_right := by decide +kernel

private def box11986_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_15_gram43_left.bind (run row11986Orientation.signs 32 0xb296b98090848490b870b0a8917290729271405184a054a0b870b0a871838053b87081702170b0a87285807382537053405154a0a980325090a870a5a87591a4a7538153405154a032a0a350a1505130))).map Grid.toRows)
private def box11986_15_gram44_run0 : Option (Grid 12) := box11986_15_gram44_run0Rows.map Grid.ofRows
private theorem box11986_15_gram44_run0_eq : (box11986_15_gram43_left.bind (run row11986Orientation.signs 32 0xb296b98090848490b870b0a8917290729271405184a054a0b870b0a871838053b87081702170b0a87285807382537053405154a0a980325090a870a5a87591a4a7538153405154a032a0a350a1505130)) = box11986_15_gram44_run0 := by decide +kernel

private def box11986_15_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_15_gram44_run0.bind (run row11986Orientation.signs 8 0xb296b98090848490b870b0a891729072))).map Grid.toRows)
private def box11986_15_gram44_run32 : Option (Grid 12) := box11986_15_gram44_run32Rows.map Grid.ofRows
private theorem box11986_15_gram44_run32_eq : (box11986_15_gram44_run0.bind (run row11986Orientation.signs 8 0xb296b98090848490b870b0a891729072)) = box11986_15_gram44_run32 := by decide +kernel

private theorem box11986_15_gram44_run : box11986_15_gram43_left.bind (run row11986Orientation.signs 40 0xb296b98090848490b870b0a8917290729271405184a054a0b870b0a871838053b87081702170b0a87285807382537053405154a0a980325090a870a5a87591a4a7538153405154a032a0a350a1505130) = box11986_15_gram44_run32 :=
  run_from_eq row11986Orientation.signs 32 8 0xb296b98090848490b870b0a8917290729271405184a054a0b870b0a871838053b87081702170b0a87285807382537053405154a0a980325090a870a5a87591a4a7538153405154a032a0a350a1505130 box11986_15_gram44_run0_eq (box11986_15_gram44_run32_eq)

private def box11986_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_15_gram44_run32 0 0 0 10 (95046842591981) false).map Grid.toRows)
private def box11986_15_gram44_left : Option (Grid 12) := box11986_15_gram44_leftRows.map Grid.ofRows
private theorem box11986_15_gram44_left_eq : splitChild? row11986Orientation.signs box11986_15_gram44_run32 0 0 0 10 (95046842591981) false = box11986_15_gram44_left := by decide +kernel

private def box11986_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_15_gram44_run32 0 0 0 10 (95046842591981) true).map Grid.toRows)
private def box11986_15_gram44_right : Option (Grid 12) := box11986_15_gram44_rightRows.map Grid.ofRows
private theorem box11986_15_gram44_right_eq : splitChild? row11986Orientation.signs box11986_15_gram44_run32 0 0 0 10 (95046842591981) true = box11986_15_gram44_right := by decide +kernel

private def box11986_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_15_gram44_left.bind (run row11986Orientation.signs 30 0x741074ba409880a570a5a875a753a7b2a3b2b372907292b6b296b9629271b9809780b480b870b270b0a8a87591849084a753405184a054a0a350a250))).map Grid.toRows)
private def box11986_15_gram45_run0 : Option (Grid 12) := box11986_15_gram45_run0Rows.map Grid.ofRows
private theorem box11986_15_gram45_run0_eq : (box11986_15_gram44_left.bind (run row11986Orientation.signs 30 0x741074ba409880a570a5a875a753a7b2a3b2b372907292b6b296b9629271b9809780b480b870b270b0a8a87591849084a753405184a054a0a350a250)) = box11986_15_gram45_run0 := by decide +kernel

private theorem box11986_15_gram45_run : box11986_15_gram44_left.bind (run row11986Orientation.signs 30 0x741074ba409880a570a5a875a753a7b2a3b2b372907292b6b296b9629271b9809780b480b870b270b0a8a87591849084a753405184a054a0a350a250) = box11986_15_gram45_run0 :=
  box11986_15_gram45_run0_eq

def box11986_15_gram45 : Tree 12 := .close 30 0x741074ba409880a570a5a875a753a7b2a3b2b372907292b6b296b9629271b9809780b480b870b270b0a8a87591849084a753405184a054a0a350a250
private theorem box11986_15_gram45_checked : box11986_15_gram45.checkToFrom row11986Orientation.signs (fun _ => false) box11986_15_gram44_left = true :=
  Tree.checkToFrom_close_eq box11986_15_gram45_run (by decide +kernel)

private def box11986_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_15_gram44_right.bind (run row11986Orientation.signs 32 0xa1949172a9809780a13090a892b6a875a375a7b29072b980b870b270a940b0a892b6b296b0729072b96292719071b980b870b270b0a8b29691a4b96292719071b980b870b270a940a130b0a8a87591a49084a753405184a054a0a350a250a150a940))).map Grid.toRows)
private def box11986_15_gram46_run0 : Option (Grid 12) := box11986_15_gram46_run0Rows.map Grid.ofRows
private theorem box11986_15_gram46_run0_eq : (box11986_15_gram44_right.bind (run row11986Orientation.signs 32 0xa1949172a9809780a13090a892b6a875a375a7b29072b980b870b270a940b0a892b6b296b0729072b96292719071b980b870b270b0a8b29691a4b96292719071b980b870b270a940a130b0a8a87591a49084a753405184a054a0a350a250a150a940)) = box11986_15_gram46_run0 := by decide +kernel

private def box11986_15_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_15_gram46_run0.bind (run row11986Orientation.signs 17 0xa1949172a9809780a13090a892b6a875a375a7b29072b980b870b270a940b0a892b6))).map Grid.toRows)
private def box11986_15_gram46_run32 : Option (Grid 12) := box11986_15_gram46_run32Rows.map Grid.ofRows
private theorem box11986_15_gram46_run32_eq : (box11986_15_gram46_run0.bind (run row11986Orientation.signs 17 0xa1949172a9809780a13090a892b6a875a375a7b29072b980b870b270a940b0a892b6)) = box11986_15_gram46_run32 := by decide +kernel

private theorem box11986_15_gram46_run : box11986_15_gram44_right.bind (run row11986Orientation.signs 49 0xa1949172a9809780a13090a892b6a875a375a7b29072b980b870b270a940b0a892b6b296b0729072b96292719071b980b870b270b0a8b29691a4b96292719071b980b870b270a940a130b0a8a87591a49084a753405184a054a0a350a250a150a940) = box11986_15_gram46_run32 :=
  run_from_eq row11986Orientation.signs 32 17 0xa1949172a9809780a13090a892b6a875a375a7b29072b980b870b270a940b0a892b6b296b0729072b96292719071b980b870b270b0a8b29691a4b96292719071b980b870b270a940a130b0a8a87591a49084a753405184a054a0a350a250a150a940 box11986_15_gram46_run0_eq (box11986_15_gram46_run32_eq)

def box11986_15_gram46 : Tree 12 := .close 49 0xa1949172a9809780a13090a892b6a875a375a7b29072b980b870b270a940b0a892b6b296b0729072b96292719071b980b870b270b0a8b29691a4b96292719071b980b870b270a940a130b0a8a87591a49084a753405184a054a0a350a250a150a940
private theorem box11986_15_gram46_checked : box11986_15_gram46.checkToFrom row11986Orientation.signs (fun _ => false) box11986_15_gram44_right = true :=
  Tree.checkToFrom_close_eq box11986_15_gram46_run (by decide +kernel)

def box11986_15_gram44 : Tree 12 := .split 40 0xb296b98090848490b870b0a8917290729271405184a054a0b870b0a871838053b87081702170b0a87285807382537053405154a0a980325090a870a5a87591a4a7538153405154a032a0a350a1505130 0 10 (95046842591981) box11986_15_gram45 box11986_15_gram46
private theorem box11986_15_gram44_checked : box11986_15_gram44.checkToFrom row11986Orientation.signs (fun _ => false) box11986_15_gram43_left = true :=
  Tree.checkToFrom_split_eq box11986_15_gram44_run box11986_15_gram44_left_eq box11986_15_gram44_right_eq box11986_15_gram45_checked box11986_15_gram46_checked

private def box11986_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_15_gram43_right.bind (run row11986Orientation.signs 32 0xa7b2b2969271b970b0a892b69174718381539172b072907292719071b970b870b270217092b6b296917451747183745381539172b072907292719071435154a0b970b2702170b296917451747183745381539172b0729072b962927190714071b9702170b29643759174517471837453815391729072b96292719071435154a0b9702170b296437591745174907474539072b96292714071435154a0b27074bab296728582539172407132a0b970b470217074ba74539072927190714071b45174ba728554a3b451435154a0b1702170b1304310b0a890a8b5a782a580a570a5a8757183a753a25382538153705340a132a051a0a350a250a1505130))).map Grid.toRows)
private def box11986_15_gram47_run0 : Option (Grid 12) := box11986_15_gram47_run0Rows.map Grid.ofRows
private theorem box11986_15_gram47_run0_eq : (box11986_15_gram43_right.bind (run row11986Orientation.signs 32 0xa7b2b2969271b970b0a892b69174718381539172b072907292719071b970b870b270217092b6b296917451747183745381539172b072907292719071435154a0b970b2702170b296917451747183745381539172b0729072b962927190714071b9702170b29643759174517471837453815391729072b96292719071435154a0b9702170b296437591745174907474539072b96292714071435154a0b27074bab296728582539172407132a0b970b470217074ba74539072927190714071b45174ba728554a3b451435154a0b1702170b1304310b0a890a8b5a782a580a570a5a8757183a753a25382538153705340a132a051a0a350a250a1505130)) = box11986_15_gram47_run0 := by decide +kernel

private def box11986_15_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_15_gram47_run0.bind (run row11986Orientation.signs 32 0xa7b2b2969271b970b0a892b69174718381539172b072907292719071b970b870b270217092b6b296917451747183745381539172b072907292719071435154a0b970b2702170b296917451747183745381539172b0729072b962927190714071b9702170b29643759174517471837453815391729072b96292719071435154a0b9702170b296437591745174907474539072b96292714071435154a0b27074bab296728582539172407132a0b970b470217074ba7453907292719071))).map Grid.toRows)
private def box11986_15_gram47_run32 : Option (Grid 12) := box11986_15_gram47_run32Rows.map Grid.ofRows
private theorem box11986_15_gram47_run32_eq : (box11986_15_gram47_run0.bind (run row11986Orientation.signs 32 0xa7b2b2969271b970b0a892b69174718381539172b072907292719071b970b870b270217092b6b296917451747183745381539172b072907292719071435154a0b970b2702170b296917451747183745381539172b0729072b962927190714071b9702170b29643759174517471837453815391729072b96292719071435154a0b9702170b296437591745174907474539072b96292714071435154a0b27074bab296728582539172407132a0b970b470217074ba7453907292719071)) = box11986_15_gram47_run32 := by decide +kernel

private def box11986_15_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_15_gram47_run32.bind (run row11986Orientation.signs 32 0xa7b2b2969271b970b0a892b69174718381539172b072907292719071b970b870b270217092b6b296917451747183745381539172b072907292719071435154a0b970b2702170b296917451747183745381539172b0729072b962927190714071b9702170b29643759174517471837453815391729072b96292719071))).map Grid.toRows)
private def box11986_15_gram47_run64 : Option (Grid 12) := box11986_15_gram47_run64Rows.map Grid.ofRows
private theorem box11986_15_gram47_run64_eq : (box11986_15_gram47_run32.bind (run row11986Orientation.signs 32 0xa7b2b2969271b970b0a892b69174718381539172b072907292719071b970b870b270217092b6b296917451747183745381539172b072907292719071435154a0b970b2702170b296917451747183745381539172b0729072b962927190714071b9702170b29643759174517471837453815391729072b96292719071)) = box11986_15_gram47_run64 := by decide +kernel

private def box11986_15_gram47_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_15_gram47_run64.bind (run row11986Orientation.signs 30 0xa7b2b2969271b970b0a892b69174718381539172b072907292719071b970b870b270217092b6b296917451747183745381539172b072907292719071))).map Grid.toRows)
private def box11986_15_gram47_run96 : Option (Grid 12) := box11986_15_gram47_run96Rows.map Grid.ofRows
private theorem box11986_15_gram47_run96_eq : (box11986_15_gram47_run64.bind (run row11986Orientation.signs 30 0xa7b2b2969271b970b0a892b69174718381539172b072907292719071b970b870b270217092b6b296917451747183745381539172b072907292719071)) = box11986_15_gram47_run96 := by decide +kernel

private theorem box11986_15_gram47_run : box11986_15_gram43_right.bind (run row11986Orientation.signs 126 0xa7b2b2969271b970b0a892b69174718381539172b072907292719071b970b870b270217092b6b296917451747183745381539172b072907292719071435154a0b970b2702170b296917451747183745381539172b0729072b962927190714071b9702170b29643759174517471837453815391729072b96292719071435154a0b9702170b296437591745174907474539072b96292714071435154a0b27074bab296728582539172407132a0b970b470217074ba74539072927190714071b45174ba728554a3b451435154a0b1702170b1304310b0a890a8b5a782a580a570a5a8757183a753a25382538153705340a132a051a0a350a250a1505130) = box11986_15_gram47_run96 :=
  run_from_eq row11986Orientation.signs 32 94 0xa7b2b2969271b970b0a892b69174718381539172b072907292719071b970b870b270217092b6b296917451747183745381539172b072907292719071435154a0b970b2702170b296917451747183745381539172b0729072b962927190714071b9702170b29643759174517471837453815391729072b96292719071435154a0b9702170b296437591745174907474539072b96292714071435154a0b27074bab296728582539172407132a0b970b470217074ba74539072927190714071b45174ba728554a3b451435154a0b1702170b1304310b0a890a8b5a782a580a570a5a8757183a753a25382538153705340a132a051a0a350a250a1505130 box11986_15_gram47_run0_eq (run_from_eq row11986Orientation.signs 32 62 0xa7b2b2969271b970b0a892b69174718381539172b072907292719071b970b870b270217092b6b296917451747183745381539172b072907292719071435154a0b970b2702170b296917451747183745381539172b0729072b962927190714071b9702170b29643759174517471837453815391729072b96292719071435154a0b9702170b296437591745174907474539072b96292714071435154a0b27074bab296728582539172407132a0b970b470217074ba7453907292719071 box11986_15_gram47_run32_eq (run_from_eq row11986Orientation.signs 32 30 0xa7b2b2969271b970b0a892b69174718381539172b072907292719071b970b870b270217092b6b296917451747183745381539172b072907292719071435154a0b970b2702170b296917451747183745381539172b0729072b962927190714071b9702170b29643759174517471837453815391729072b96292719071 box11986_15_gram47_run64_eq (box11986_15_gram47_run96_eq)))

def box11986_15_gram47 : Tree 12 := .close 126 0xa7b2b2969271b970b0a892b69174718381539172b072907292719071b970b870b270217092b6b296917451747183745381539172b072907292719071435154a0b970b2702170b296917451747183745381539172b0729072b962927190714071b9702170b29643759174517471837453815391729072b96292719071435154a0b9702170b296437591745174907474539072b96292714071435154a0b27074bab296728582539172407132a0b970b470217074ba74539072927190714071b45174ba728554a3b451435154a0b1702170b1304310b0a890a8b5a782a580a570a5a8757183a753a25382538153705340a132a051a0a350a250a1505130
private theorem box11986_15_gram47_checked : box11986_15_gram47.checkToFrom row11986Orientation.signs (fun _ => false) box11986_15_gram43_right = true :=
  Tree.checkToFrom_close_eq box11986_15_gram47_run (by decide +kernel)

def box11986_15_gram43 : Tree 12 := .split 4 0xa98091a451a0a130 0 5 (117627336938131) box11986_15_gram44 box11986_15_gram47
private theorem box11986_15_gram43_checked : box11986_15_gram43.checkToFrom row11986Orientation.signs (fun _ => false) box11986_15_gram39_right = true :=
  Tree.checkToFrom_split_eq box11986_15_gram43_run box11986_15_gram43_left_eq box11986_15_gram43_right_eq box11986_15_gram44_checked box11986_15_gram47_checked

def box11986_15_gram39 : Tree 12 := .split 12 0x90719172927121707285825332a0a25382a570a532a0a250 0 10 (86227456818331) box11986_15_gram40 box11986_15_gram43
private theorem box11986_15_gram39_checked : box11986_15_gram39.checkToFrom row11986Orientation.signs (fun _ => false) box11986_15_gram38_left = true :=
  Tree.checkToFrom_split_eq box11986_15_gram39_run box11986_15_gram39_left_eq box11986_15_gram39_right_eq box11986_15_gram40_checked box11986_15_gram43_checked

private def box11986_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_15_gram38_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_15_gram48_run0 : Option (Grid 12) := box11986_15_gram48_run0Rows.map Grid.ofRows
private theorem box11986_15_gram48_run0_eq : (box11986_15_gram38_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_15_gram48_run0 := by decide +kernel

private theorem box11986_15_gram48_run : box11986_15_gram38_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_15_gram48_run0 :=
  box11986_15_gram48_run0_eq

def box11986_15_gram48 : Tree 12 := .close 1 0x5130
private theorem box11986_15_gram48_checked : box11986_15_gram48.checkToFrom row11986Orientation.signs (fun _ => false) box11986_15_gram38_right = true :=
  Tree.checkToFrom_close_eq box11986_15_gram48_run (by decide +kernel)

def box11986_15_gram38 : Tree 12 := .split 8 0x904191a4a130a37540a1a780a130a310 0 5 (132812140036813) box11986_15_gram39 box11986_15_gram48
theorem box11986_15_gram38_checked : box11986_15_gram38.checkToFrom row11986Orientation.signs (fun _ => false) box11986_15_gram37_left = true :=
  Tree.checkToFrom_split_eq box11986_15_gram38_run box11986_15_gram38_left_eq box11986_15_gram38_right_eq box11986_15_gram39_checked box11986_15_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
