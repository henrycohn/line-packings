module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box12.Bounds

/-! # Gram checks for row 21980 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21980_12_gram41_run : box21980_12_gram33_right.bind (run row21980Orientation.signs 0 0x0) = box21980_12_gram33_right :=
  run_from_zero row21980Orientation.signs 0 box21980_12_gram33_right

private def box21980_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram33_right 0 0 1 2 (98152901341856) false).map Grid.toRows)
private def box21980_12_gram41_left : Option (Grid 12) := box21980_12_gram41_leftRows.map Grid.ofRows
private theorem box21980_12_gram41_left_eq : splitChild? row21980Orientation.signs box21980_12_gram33_right 0 0 1 2 (98152901341856) false = box21980_12_gram41_left := by decide +kernel

private def box21980_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram33_right 0 0 1 2 (98152901341856) true).map Grid.toRows)
private def box21980_12_gram41_right : Option (Grid 12) := box21980_12_gram41_rightRows.map Grid.ofRows
private theorem box21980_12_gram41_right_eq : splitChild? row21980Orientation.signs box21980_12_gram33_right 0 0 1 2 (98152901341856) true = box21980_12_gram41_right := by decide +kernel

private def box21980_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram41_left.bind (run row21980Orientation.signs 6 0x742073857032405154215021))).map Grid.toRows)
private def box21980_12_gram42_run0 : Option (Grid 12) := box21980_12_gram42_run0Rows.map Grid.ofRows
private theorem box21980_12_gram42_run0_eq : (box21980_12_gram41_left.bind (run row21980Orientation.signs 6 0x742073857032405154215021)) = box21980_12_gram42_run0 := by decide +kernel

private theorem box21980_12_gram42_run : box21980_12_gram41_left.bind (run row21980Orientation.signs 6 0x742073857032405154215021) = box21980_12_gram42_run0 :=
  box21980_12_gram42_run0_eq

private def box21980_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram42_run0 0 0 1 6 (-100884545229846) false).map Grid.toRows)
private def box21980_12_gram42_left : Option (Grid 12) := box21980_12_gram42_leftRows.map Grid.ofRows
private theorem box21980_12_gram42_left_eq : splitChild? row21980Orientation.signs box21980_12_gram42_run0 0 0 1 6 (-100884545229846) false = box21980_12_gram42_left := by decide +kernel

private def box21980_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram42_run0 0 0 1 6 (-100884545229846) true).map Grid.toRows)
private def box21980_12_gram42_right : Option (Grid 12) := box21980_12_gram42_rightRows.map Grid.ofRows
private theorem box21980_12_gram42_right_eq : splitChild? row21980Orientation.signs box21980_12_gram42_run0 0 0 1 6 (-100884545229846) true = box21980_12_gram42_right := by decide +kernel

private def box21980_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram42_left.bind (run row21980Orientation.signs 1 0x5461))).map Grid.toRows)
private def box21980_12_gram43_run0 : Option (Grid 12) := box21980_12_gram43_run0Rows.map Grid.ofRows
private theorem box21980_12_gram43_run0_eq : (box21980_12_gram42_left.bind (run row21980Orientation.signs 1 0x5461)) = box21980_12_gram43_run0 := by decide +kernel

private theorem box21980_12_gram43_run : box21980_12_gram42_left.bind (run row21980Orientation.signs 1 0x5461) = box21980_12_gram43_run0 :=
  box21980_12_gram43_run0_eq

private def box21980_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram43_run0 0 0 1 2 (93177805618394) false).map Grid.toRows)
private def box21980_12_gram43_left : Option (Grid 12) := box21980_12_gram43_leftRows.map Grid.ofRows
private theorem box21980_12_gram43_left_eq : splitChild? row21980Orientation.signs box21980_12_gram43_run0 0 0 1 2 (93177805618394) false = box21980_12_gram43_left := by decide +kernel

private def box21980_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram43_run0 0 0 1 2 (93177805618394) true).map Grid.toRows)
private def box21980_12_gram43_right : Option (Grid 12) := box21980_12_gram43_rightRows.map Grid.ofRows
private theorem box21980_12_gram43_right_eq : splitChild? row21980Orientation.signs box21980_12_gram43_run0 0 0 1 2 (93177805618394) true = box21980_12_gram43_right := by decide +kernel

private def box21980_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram43_left.bind (run row21980Orientation.signs 32 0x904394609043432194604276904374614321946042769043713274614321946071204276904373627062746143616031946063b96372b352b0527132b251a051b641b4a5b1a57385a152a1324051542173215321502171203210))).map Grid.toRows)
private def box21980_12_gram44_run0 : Option (Grid 12) := box21980_12_gram44_run0Rows.map Grid.ofRows
private theorem box21980_12_gram44_run0_eq : (box21980_12_gram43_left.bind (run row21980Orientation.signs 32 0x904394609043432194604276904374614321946042769043713274614321946071204276904373627062746143616031946063b96372b352b0527132b251a051b641b4a5b1a57385a152a1324051542173215321502171203210)) = box21980_12_gram44_run0 := by decide +kernel

private def box21980_12_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram44_run0.bind (run row21980Orientation.signs 13 0x9043946090434321946042769043746143219460427690437132))).map Grid.toRows)
private def box21980_12_gram44_run32 : Option (Grid 12) := box21980_12_gram44_run32Rows.map Grid.ofRows
private theorem box21980_12_gram44_run32_eq : (box21980_12_gram44_run0.bind (run row21980Orientation.signs 13 0x9043946090434321946042769043746143219460427690437132)) = box21980_12_gram44_run32 := by decide +kernel

private theorem box21980_12_gram44_run : box21980_12_gram43_left.bind (run row21980Orientation.signs 45 0x904394609043432194604276904374614321946042769043713274614321946071204276904373627062746143616031946063b96372b352b0527132b251a051b641b4a5b1a57385a152a1324051542173215321502171203210) = box21980_12_gram44_run32 :=
  run_from_eq row21980Orientation.signs 32 13 0x904394609043432194604276904374614321946042769043713274614321946071204276904373627062746143616031946063b96372b352b0527132b251a051b641b4a5b1a57385a152a1324051542173215321502171203210 box21980_12_gram44_run0_eq (box21980_12_gram44_run32_eq)

private def box21980_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram44_run32 0 0 1 6 (-104251129214049) false).map Grid.toRows)
private def box21980_12_gram44_left : Option (Grid 12) := box21980_12_gram44_leftRows.map Grid.ofRows
private theorem box21980_12_gram44_left_eq : splitChild? row21980Orientation.signs box21980_12_gram44_run32 0 0 1 6 (-104251129214049) false = box21980_12_gram44_left := by decide +kernel

private def box21980_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram44_run32 0 0 1 6 (-104251129214049) true).map Grid.toRows)
private def box21980_12_gram44_right : Option (Grid 12) := box21980_12_gram44_rightRows.map Grid.ofRows
private theorem box21980_12_gram44_right_eq : splitChild? row21980Orientation.signs box21980_12_gram44_run32 0 0 1 6 (-104251129214049) true = box21980_12_gram44_right := by decide +kernel

private def box21980_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram44_left.bind (run row21980Orientation.signs 32 0x40b940a9a9b5a0b5b4a5b06595b4a0b4b094904365324361405194b0b690b49095609460a940631095ba54ba63b9a0b5b4a5b065b0949043b3526532546143614051b6416031a9b094b0b690b4909460a940631063b9b296b4a5b065a065b09492439043b352653254614361405154316031b6909460a6409230631063b9b296b06592439043653243614051b6416031b6909460631063b9b4a5b0659043653254614361b6416031b690946092306310))).map Grid.toRows)
private def box21980_12_gram45_run0 : Option (Grid 12) := box21980_12_gram45_run0Rows.map Grid.ofRows
private theorem box21980_12_gram45_run0_eq : (box21980_12_gram44_left.bind (run row21980Orientation.signs 32 0x40b940a9a9b5a0b5b4a5b06595b4a0b4b094904365324361405194b0b690b49095609460a940631095ba54ba63b9a0b5b4a5b065b0949043b3526532546143614051b6416031a9b094b0b690b4909460a940631063b9b296b4a5b065a065b09492439043b352653254614361405154316031b6909460a6409230631063b9b296b06592439043653243614051b6416031b6909460631063b9b4a5b0659043653254614361b6416031b690946092306310)) = box21980_12_gram45_run0 := by decide +kernel

private def box21980_12_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram45_run0.bind (run row21980Orientation.signs 32 0x40b940a9a9b5a0b5b4a5b06595b4a0b4b094904365324361405194b0b690b49095609460a940631095ba54ba63b9a0b5b4a5b065b0949043b3526532546143614051b6416031a9b094b0b690b4909460a940631063b9b296b4a5b065a065b09492439043b35265325461436140515431))).map Grid.toRows)
private def box21980_12_gram45_run32 : Option (Grid 12) := box21980_12_gram45_run32Rows.map Grid.ofRows
private theorem box21980_12_gram45_run32_eq : (box21980_12_gram45_run0.bind (run row21980Orientation.signs 32 0x40b940a9a9b5a0b5b4a5b06595b4a0b4b094904365324361405194b0b690b49095609460a940631095ba54ba63b9a0b5b4a5b065b0949043b3526532546143614051b6416031a9b094b0b690b4909460a940631063b9b296b4a5b065a065b09492439043b35265325461436140515431)) = box21980_12_gram45_run32 := by decide +kernel

private def box21980_12_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram45_run32.bind (run row21980Orientation.signs 24 0x40b940a9a9b5a0b5b4a5b06595b4a0b4b094904365324361405194b0b690b49095609460a940631095ba54ba63b9a0b5))).map Grid.toRows)
private def box21980_12_gram45_run64 : Option (Grid 12) := box21980_12_gram45_run64Rows.map Grid.ofRows
private theorem box21980_12_gram45_run64_eq : (box21980_12_gram45_run32.bind (run row21980Orientation.signs 24 0x40b940a9a9b5a0b5b4a5b06595b4a0b4b094904365324361405194b0b690b49095609460a940631095ba54ba63b9a0b5)) = box21980_12_gram45_run64 := by decide +kernel

private theorem box21980_12_gram45_run : box21980_12_gram44_left.bind (run row21980Orientation.signs 88 0x40b940a9a9b5a0b5b4a5b06595b4a0b4b094904365324361405194b0b690b49095609460a940631095ba54ba63b9a0b5b4a5b065b0949043b3526532546143614051b6416031a9b094b0b690b4909460a940631063b9b296b4a5b065a065b09492439043b352653254614361405154316031b6909460a6409230631063b9b296b06592439043653243614051b6416031b6909460631063b9b4a5b0659043653254614361b6416031b690946092306310) = box21980_12_gram45_run64 :=
  run_from_eq row21980Orientation.signs 32 56 0x40b940a9a9b5a0b5b4a5b06595b4a0b4b094904365324361405194b0b690b49095609460a940631095ba54ba63b9a0b5b4a5b065b0949043b3526532546143614051b6416031a9b094b0b690b4909460a940631063b9b296b4a5b065a065b09492439043b352653254614361405154316031b6909460a6409230631063b9b296b06592439043653243614051b6416031b6909460631063b9b4a5b0659043653254614361b6416031b690946092306310 box21980_12_gram45_run0_eq (run_from_eq row21980Orientation.signs 32 24 0x40b940a9a9b5a0b5b4a5b06595b4a0b4b094904365324361405194b0b690b49095609460a940631095ba54ba63b9a0b5b4a5b065b0949043b3526532546143614051b6416031a9b094b0b690b4909460a940631063b9b296b4a5b065a065b09492439043b35265325461436140515431 box21980_12_gram45_run32_eq (box21980_12_gram45_run64_eq))

def box21980_12_gram45 : Tree 12 := .close 88 0x40b940a9a9b5a0b5b4a5b06595b4a0b4b094904365324361405194b0b690b49095609460a940631095ba54ba63b9a0b5b4a5b065b0949043b3526532546143614051b6416031a9b094b0b690b4909460a940631063b9b296b4a5b065a065b09492439043b352653254614361405154316031b6909460a6409230631063b9b296b06592439043653243614051b6416031b6909460631063b9b4a5b0659043653254614361b6416031b690946092306310
private theorem box21980_12_gram45_checked : box21980_12_gram45.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram44_left = true :=
  Tree.checkToFrom_close_eq box21980_12_gram45_run (by decide +kernel)

private def box21980_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram44_right.bind (run row21980Orientation.signs 23 0xb065b094946390434361652194b0b690b49094606310b4a5b065b693546390436532546143614061632160216310))).map Grid.toRows)
private def box21980_12_gram46_run0 : Option (Grid 12) := box21980_12_gram46_run0Rows.map Grid.ofRows
private theorem box21980_12_gram46_run0_eq : (box21980_12_gram44_right.bind (run row21980Orientation.signs 23 0xb065b094946390434361652194b0b690b49094606310b4a5b065b693546390436532546143614061632160216310)) = box21980_12_gram46_run0 := by decide +kernel

private theorem box21980_12_gram46_run : box21980_12_gram44_right.bind (run row21980Orientation.signs 23 0xb065b094946390434361652194b0b690b49094606310b4a5b065b693546390436532546143614061632160216310) = box21980_12_gram46_run0 :=
  box21980_12_gram46_run0_eq

def box21980_12_gram46 : Tree 12 := .close 23 0xb065b094946390434361652194b0b690b49094606310b4a5b065b693546390436532546143614061632160216310
private theorem box21980_12_gram46_checked : box21980_12_gram46.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box21980_12_gram46_run (by decide +kernel)

def box21980_12_gram44 : Tree 12 := .split 45 0x904394609043432194604276904374614321946042769043713274614321946071204276904373627062746143616031946063b96372b352b0527132b251a051b641b4a5b1a57385a152a1324051542173215321502171203210 1 6 (-104251129214049) box21980_12_gram45 box21980_12_gram46
private theorem box21980_12_gram44_checked : box21980_12_gram44.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram43_left = true :=
  Tree.checkToFrom_split_eq box21980_12_gram44_run box21980_12_gram44_left_eq box21980_12_gram44_right_eq box21980_12_gram45_checked box21980_12_gram46_checked

private def box21980_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram43_right.bind (run row21980Orientation.signs 32 0xb065b690b0659043b6909460b0659043b6909460b0659043b6909460b0659043b6909460b06590434321b69094604276b06590437461b69094609043713243219460427673859043753274619460904365327132436160314321946063b973856372b352b0527532b251b641b4a5b1a57385a1527532a1324051542173215321502171203210))).map Grid.toRows)
private def box21980_12_gram47_run0 : Option (Grid 12) := box21980_12_gram47_run0Rows.map Grid.ofRows
private theorem box21980_12_gram47_run0_eq : (box21980_12_gram43_right.bind (run row21980Orientation.signs 32 0xb065b690b0659043b6909460b0659043b6909460b0659043b6909460b0659043b6909460b06590434321b69094604276b06590437461b69094609043713243219460427673859043753274619460904365327132436160314321946063b973856372b352b0527532b251b641b4a5b1a57385a1527532a1324051542173215321502171203210)) = box21980_12_gram47_run0 := by decide +kernel

private def box21980_12_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram47_run0.bind (run row21980Orientation.signs 32 0xb065b690b0659043b6909460b0659043b6909460b0659043b6909460b0659043b6909460b06590434321b69094604276b06590437461b6909460904371324321946042767385))).map Grid.toRows)
private def box21980_12_gram47_run32 : Option (Grid 12) := box21980_12_gram47_run32Rows.map Grid.ofRows
private theorem box21980_12_gram47_run32_eq : (box21980_12_gram47_run0.bind (run row21980Orientation.signs 32 0xb065b690b0659043b6909460b0659043b6909460b0659043b6909460b0659043b6909460b06590434321b69094604276b06590437461b6909460904371324321946042767385)) = box21980_12_gram47_run32 := by decide +kernel

private def box21980_12_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram47_run32.bind (run row21980Orientation.signs 3 0xb065b690b065))).map Grid.toRows)
private def box21980_12_gram47_run64 : Option (Grid 12) := box21980_12_gram47_run64Rows.map Grid.ofRows
private theorem box21980_12_gram47_run64_eq : (box21980_12_gram47_run32.bind (run row21980Orientation.signs 3 0xb065b690b065)) = box21980_12_gram47_run64 := by decide +kernel

private theorem box21980_12_gram47_run : box21980_12_gram43_right.bind (run row21980Orientation.signs 67 0xb065b690b0659043b6909460b0659043b6909460b0659043b6909460b0659043b6909460b06590434321b69094604276b06590437461b69094609043713243219460427673859043753274619460904365327132436160314321946063b973856372b352b0527532b251b641b4a5b1a57385a1527532a1324051542173215321502171203210) = box21980_12_gram47_run64 :=
  run_from_eq row21980Orientation.signs 32 35 0xb065b690b0659043b6909460b0659043b6909460b0659043b6909460b0659043b6909460b06590434321b69094604276b06590437461b69094609043713243219460427673859043753274619460904365327132436160314321946063b973856372b352b0527532b251b641b4a5b1a57385a1527532a1324051542173215321502171203210 box21980_12_gram47_run0_eq (run_from_eq row21980Orientation.signs 32 3 0xb065b690b0659043b6909460b0659043b6909460b0659043b6909460b0659043b6909460b06590434321b69094604276b06590437461b6909460904371324321946042767385 box21980_12_gram47_run32_eq (box21980_12_gram47_run64_eq))

private def box21980_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram47_run64 0 0 1 6 (-104251129214049) false).map Grid.toRows)
private def box21980_12_gram47_left : Option (Grid 12) := box21980_12_gram47_leftRows.map Grid.ofRows
private theorem box21980_12_gram47_left_eq : splitChild? row21980Orientation.signs box21980_12_gram47_run64 0 0 1 6 (-104251129214049) false = box21980_12_gram47_left := by decide +kernel

private def box21980_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram47_run64 0 0 1 6 (-104251129214049) true).map Grid.toRows)
private def box21980_12_gram47_right : Option (Grid 12) := box21980_12_gram47_rightRows.map Grid.ofRows
private theorem box21980_12_gram47_right_eq : splitChild? row21980Orientation.signs box21980_12_gram47_run64 0 0 1 6 (-104251129214049) true = box21980_12_gram47_right := by decide +kernel

private def box21980_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram47_left.bind (run row21980Orientation.signs 32 0xb490946040b9b4a5b065b09490436532946143614051543194b0b690b490946063b9b4a5b065b094916491639043b352653294614361b2514051b641543194b0b690916063b9b4a5b1a5a165b06591639043653254614361b641603165216321b690))).map Grid.toRows)
private def box21980_12_gram48_run0 : Option (Grid 12) := box21980_12_gram48_run0Rows.map Grid.ofRows
private theorem box21980_12_gram48_run0_eq : (box21980_12_gram47_left.bind (run row21980Orientation.signs 32 0xb490946040b9b4a5b065b09490436532946143614051543194b0b690b490946063b9b4a5b065b094916491639043b352653294614361b2514051b641543194b0b690916063b9b4a5b1a5a165b06591639043653254614361b641603165216321b690)) = box21980_12_gram48_run0 := by decide +kernel

private def box21980_12_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram48_run0.bind (run row21980Orientation.signs 17 0xb490946040b9b4a5b065b09490436532946143614051543194b0b690b490946063b9))).map Grid.toRows)
private def box21980_12_gram48_run32 : Option (Grid 12) := box21980_12_gram48_run32Rows.map Grid.ofRows
private theorem box21980_12_gram48_run32_eq : (box21980_12_gram48_run0.bind (run row21980Orientation.signs 17 0xb490946040b9b4a5b065b09490436532946143614051543194b0b690b490946063b9)) = box21980_12_gram48_run32 := by decide +kernel

private theorem box21980_12_gram48_run : box21980_12_gram47_left.bind (run row21980Orientation.signs 49 0xb490946040b9b4a5b065b09490436532946143614051543194b0b690b490946063b9b4a5b065b094916491639043b352653294614361b2514051b641543194b0b690916063b9b4a5b1a5a165b06591639043653254614361b641603165216321b690) = box21980_12_gram48_run32 :=
  run_from_eq row21980Orientation.signs 32 17 0xb490946040b9b4a5b065b09490436532946143614051543194b0b690b490946063b9b4a5b065b094916491639043b352653294614361b2514051b641543194b0b690916063b9b4a5b1a5a165b06591639043653254614361b641603165216321b690 box21980_12_gram48_run0_eq (box21980_12_gram48_run32_eq)

def box21980_12_gram48 : Tree 12 := .close 49 0xb490946040b9b4a5b065b09490436532946143614051543194b0b690b490946063b9b4a5b065b094916491639043b352653294614361b2514051b641543194b0b690916063b9b4a5b1a5a165b06591639043653254614361b641603165216321b690
private theorem box21980_12_gram48_checked : box21980_12_gram48.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram47_left = true :=
  Tree.checkToFrom_close_eq box21980_12_gram48_run (by decide +kernel)

private def box21980_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram47_right.bind (run row21980Orientation.signs 32 0x40b9b4a5b0656541b69054bab4909460b065b094904394b0b6909460b06590436532436194b0b6909460631063b9b0659043653243614051b6416031b6909460631063b9b4a5b065904354614361b6416031b690))).map Grid.toRows)
private def box21980_12_gram49_run0 : Option (Grid 12) := box21980_12_gram49_run0Rows.map Grid.ofRows
private theorem box21980_12_gram49_run0_eq : (box21980_12_gram47_right.bind (run row21980Orientation.signs 32 0x40b9b4a5b0656541b69054bab4909460b065b094904394b0b6909460b06590436532436194b0b6909460631063b9b0659043653243614051b6416031b6909460631063b9b4a5b065904354614361b6416031b690)) = box21980_12_gram49_run0 := by decide +kernel

private def box21980_12_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram49_run0.bind (run row21980Orientation.signs 10 0x40b9b4a5b0656541b69054bab4909460b065b094))).map Grid.toRows)
private def box21980_12_gram49_run32 : Option (Grid 12) := box21980_12_gram49_run32Rows.map Grid.ofRows
private theorem box21980_12_gram49_run32_eq : (box21980_12_gram49_run0.bind (run row21980Orientation.signs 10 0x40b9b4a5b0656541b69054bab4909460b065b094)) = box21980_12_gram49_run32 := by decide +kernel

private theorem box21980_12_gram49_run : box21980_12_gram47_right.bind (run row21980Orientation.signs 42 0x40b9b4a5b0656541b69054bab4909460b065b094904394b0b6909460b06590436532436194b0b6909460631063b9b0659043653243614051b6416031b6909460631063b9b4a5b065904354614361b6416031b690) = box21980_12_gram49_run32 :=
  run_from_eq row21980Orientation.signs 32 10 0x40b9b4a5b0656541b69054bab4909460b065b094904394b0b6909460b06590436532436194b0b6909460631063b9b0659043653243614051b6416031b6909460631063b9b4a5b065904354614361b6416031b690 box21980_12_gram49_run0_eq (box21980_12_gram49_run32_eq)

def box21980_12_gram49 : Tree 12 := .close 42 0x40b9b4a5b0656541b69054bab4909460b065b094904394b0b6909460b06590436532436194b0b6909460631063b9b0659043653243614051b6416031b6909460631063b9b4a5b065904354614361b6416031b690
private theorem box21980_12_gram49_checked : box21980_12_gram49.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram47_right = true :=
  Tree.checkToFrom_close_eq box21980_12_gram49_run (by decide +kernel)

def box21980_12_gram47 : Tree 12 := .split 67 0xb065b690b0659043b6909460b0659043b6909460b0659043b6909460b0659043b6909460b06590434321b69094604276b06590437461b69094609043713243219460427673859043753274619460904365327132436160314321946063b973856372b352b0527532b251b641b4a5b1a57385a1527532a1324051542173215321502171203210 1 6 (-104251129214049) box21980_12_gram48 box21980_12_gram49
private theorem box21980_12_gram47_checked : box21980_12_gram47.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram43_right = true :=
  Tree.checkToFrom_split_eq box21980_12_gram47_run box21980_12_gram47_left_eq box21980_12_gram47_right_eq box21980_12_gram48_checked box21980_12_gram49_checked

def box21980_12_gram43 : Tree 12 := .split 1 0x5461 1 2 (93177805618394) box21980_12_gram44 box21980_12_gram47
private theorem box21980_12_gram43_checked : box21980_12_gram43.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram42_left = true :=
  Tree.checkToFrom_split_eq box21980_12_gram43_run box21980_12_gram43_left_eq box21980_12_gram43_right_eq box21980_12_gram44_checked box21980_12_gram47_checked

private theorem box21980_12_gram50_run : box21980_12_gram42_right.bind (run row21980Orientation.signs 0 0x0) = box21980_12_gram42_right :=
  run_from_zero row21980Orientation.signs 0 box21980_12_gram42_right

private def box21980_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram42_right 0 0 1 2 (93177805618394) false).map Grid.toRows)
private def box21980_12_gram50_left : Option (Grid 12) := box21980_12_gram50_leftRows.map Grid.ofRows
private theorem box21980_12_gram50_left_eq : splitChild? row21980Orientation.signs box21980_12_gram42_right 0 0 1 2 (93177805618394) false = box21980_12_gram50_left := by decide +kernel

private def box21980_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram42_right 0 0 1 2 (93177805618394) true).map Grid.toRows)
private def box21980_12_gram50_right : Option (Grid 12) := box21980_12_gram50_rightRows.map Grid.ofRows
private theorem box21980_12_gram50_right_eq : splitChild? row21980Orientation.signs box21980_12_gram42_right 0 0 1 2 (93177805618394) true = box21980_12_gram50_right := by decide +kernel

private def box21980_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram50_left.bind (run row21980Orientation.signs 4 0x7162713271203210))).map Grid.toRows)
private def box21980_12_gram51_run0 : Option (Grid 12) := box21980_12_gram51_run0Rows.map Grid.ofRows
private theorem box21980_12_gram51_run0_eq : (box21980_12_gram50_left.bind (run row21980Orientation.signs 4 0x7162713271203210)) = box21980_12_gram51_run0 := by decide +kernel

private theorem box21980_12_gram51_run : box21980_12_gram50_left.bind (run row21980Orientation.signs 4 0x7162713271203210) = box21980_12_gram51_run0 :=
  box21980_12_gram51_run0_eq

def box21980_12_gram51 : Tree 12 := .close 4 0x7162713271203210
private theorem box21980_12_gram51_checked : box21980_12_gram51.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram50_left = true :=
  Tree.checkToFrom_close_eq box21980_12_gram51_run (by decide +kernel)

private def box21980_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram50_right.bind (run row21980Orientation.signs 18 0x6372713240516031542173856372b3527532b251b1a57385a152a1325321502171203210))).map Grid.toRows)
private def box21980_12_gram52_run0 : Option (Grid 12) := box21980_12_gram52_run0Rows.map Grid.ofRows
private theorem box21980_12_gram52_run0_eq : (box21980_12_gram50_right.bind (run row21980Orientation.signs 18 0x6372713240516031542173856372b3527532b251b1a57385a152a1325321502171203210)) = box21980_12_gram52_run0 := by decide +kernel

private theorem box21980_12_gram52_run : box21980_12_gram50_right.bind (run row21980Orientation.signs 18 0x6372713240516031542173856372b3527532b251b1a57385a152a1325321502171203210) = box21980_12_gram52_run0 :=
  box21980_12_gram52_run0_eq

private def box21980_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram52_run0 0 0 1 6 (-97517961245644) false).map Grid.toRows)
private def box21980_12_gram52_left : Option (Grid 12) := box21980_12_gram52_leftRows.map Grid.ofRows
private theorem box21980_12_gram52_left_eq : splitChild? row21980Orientation.signs box21980_12_gram52_run0 0 0 1 6 (-97517961245644) false = box21980_12_gram52_left := by decide +kernel

private def box21980_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram52_run0 0 0 1 6 (-97517961245644) true).map Grid.toRows)
private def box21980_12_gram52_right : Option (Grid 12) := box21980_12_gram52_rightRows.map Grid.ofRows
private theorem box21980_12_gram52_right_eq : splitChild? row21980Orientation.signs box21980_12_gram52_run0 0 0 1 6 (-97517961245644) true = box21980_12_gram52_right := by decide +kernel

private def box21980_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram52_left.bind (run row21980Orientation.signs 32 0x40b9b4a5b0659043653243614051632194b0b690946054ba63b9b065b0949043405194b0b690b4909460b640b4a5b065b09490435461436194b0b690946063b9b0659043653243614051b64194b0b690946063b9b4a5b065904354614051b64194b0b6909460b4a5b0659043653254614361b69094606310b0659043653243616031b6909460631063b99043b352b0524361b251b6416031946063b9b1a59043a14243614051b641946063104276b4a59043746154614361603194606310))).map Grid.toRows)
private def box21980_12_gram53_run0 : Option (Grid 12) := box21980_12_gram53_run0Rows.map Grid.ofRows
private theorem box21980_12_gram53_run0_eq : (box21980_12_gram52_left.bind (run row21980Orientation.signs 32 0x40b9b4a5b0659043653243614051632194b0b690946054ba63b9b065b0949043405194b0b690b4909460b640b4a5b065b09490435461436194b0b690946063b9b0659043653243614051b64194b0b690946063b9b4a5b065904354614051b64194b0b6909460b4a5b0659043653254614361b69094606310b0659043653243616031b6909460631063b99043b352b0524361b251b6416031946063b9b1a59043a14243614051b641946063104276b4a59043746154614361603194606310)) = box21980_12_gram53_run0 := by decide +kernel

private def box21980_12_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram53_run0.bind (run row21980Orientation.signs 32 0x40b9b4a5b0659043653243614051632194b0b690946054ba63b9b065b0949043405194b0b690b4909460b640b4a5b065b09490435461436194b0b690946063b9b0659043653243614051b64194b0b690946063b9b4a5b065904354614051b64194b0b6909460b4a5b0659043653254614361b69094606310b06590436532))).map Grid.toRows)
private def box21980_12_gram53_run32 : Option (Grid 12) := box21980_12_gram53_run32Rows.map Grid.ofRows
private theorem box21980_12_gram53_run32_eq : (box21980_12_gram53_run0.bind (run row21980Orientation.signs 32 0x40b9b4a5b0659043653243614051632194b0b690946054ba63b9b065b0949043405194b0b690b4909460b640b4a5b065b09490435461436194b0b690946063b9b0659043653243614051b64194b0b690946063b9b4a5b065904354614051b64194b0b6909460b4a5b0659043653254614361b69094606310b06590436532)) = box21980_12_gram53_run32 := by decide +kernel

private def box21980_12_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram53_run32.bind (run row21980Orientation.signs 31 0x40b9b4a5b0659043653243614051632194b0b690946054ba63b9b065b0949043405194b0b690b4909460b640b4a5b065b09490435461436194b0b6909460))).map Grid.toRows)
private def box21980_12_gram53_run64 : Option (Grid 12) := box21980_12_gram53_run64Rows.map Grid.ofRows
private theorem box21980_12_gram53_run64_eq : (box21980_12_gram53_run32.bind (run row21980Orientation.signs 31 0x40b9b4a5b0659043653243614051632194b0b690946054ba63b9b065b0949043405194b0b690b4909460b640b4a5b065b09490435461436194b0b6909460)) = box21980_12_gram53_run64 := by decide +kernel

private theorem box21980_12_gram53_run : box21980_12_gram52_left.bind (run row21980Orientation.signs 95 0x40b9b4a5b0659043653243614051632194b0b690946054ba63b9b065b0949043405194b0b690b4909460b640b4a5b065b09490435461436194b0b690946063b9b0659043653243614051b64194b0b690946063b9b4a5b065904354614051b64194b0b6909460b4a5b0659043653254614361b69094606310b0659043653243616031b6909460631063b99043b352b0524361b251b6416031946063b9b1a59043a14243614051b641946063104276b4a59043746154614361603194606310) = box21980_12_gram53_run64 :=
  run_from_eq row21980Orientation.signs 32 63 0x40b9b4a5b0659043653243614051632194b0b690946054ba63b9b065b0949043405194b0b690b4909460b640b4a5b065b09490435461436194b0b690946063b9b0659043653243614051b64194b0b690946063b9b4a5b065904354614051b64194b0b6909460b4a5b0659043653254614361b69094606310b0659043653243616031b6909460631063b99043b352b0524361b251b6416031946063b9b1a59043a14243614051b641946063104276b4a59043746154614361603194606310 box21980_12_gram53_run0_eq (run_from_eq row21980Orientation.signs 32 31 0x40b9b4a5b0659043653243614051632194b0b690946054ba63b9b065b0949043405194b0b690b4909460b640b4a5b065b09490435461436194b0b690946063b9b0659043653243614051b64194b0b690946063b9b4a5b065904354614051b64194b0b6909460b4a5b0659043653254614361b69094606310b06590436532 box21980_12_gram53_run32_eq (box21980_12_gram53_run64_eq))

def box21980_12_gram53 : Tree 12 := .close 95 0x40b9b4a5b0659043653243614051632194b0b690946054ba63b9b065b0949043405194b0b690b4909460b640b4a5b065b09490435461436194b0b690946063b9b0659043653243614051b64194b0b690946063b9b4a5b065904354614051b64194b0b6909460b4a5b0659043653254614361b69094606310b0659043653243616031b6909460631063b99043b352b0524361b251b6416031946063b9b1a59043a14243614051b641946063104276b4a59043746154614361603194606310
private theorem box21980_12_gram53_checked : box21980_12_gram53.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram52_left = true :=
  Tree.checkToFrom_close_eq box21980_12_gram53_run (by decide +kernel)

private def box21980_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram52_right.bind (run row21980Orientation.signs 2 0x60316321))).map Grid.toRows)
private def box21980_12_gram54_run0 : Option (Grid 12) := box21980_12_gram54_run0Rows.map Grid.ofRows
private theorem box21980_12_gram54_run0_eq : (box21980_12_gram52_right.bind (run row21980Orientation.signs 2 0x60316321)) = box21980_12_gram54_run0 := by decide +kernel

private theorem box21980_12_gram54_run : box21980_12_gram52_right.bind (run row21980Orientation.signs 2 0x60316321) = box21980_12_gram54_run0 :=
  box21980_12_gram54_run0_eq

def box21980_12_gram54 : Tree 12 := .close 2 0x60316321
private theorem box21980_12_gram54_checked : box21980_12_gram54.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram52_right = true :=
  Tree.checkToFrom_close_eq box21980_12_gram54_run (by decide +kernel)

def box21980_12_gram52 : Tree 12 := .split 18 0x6372713240516031542173856372b3527532b251b1a57385a152a1325321502171203210 1 6 (-97517961245644) box21980_12_gram53 box21980_12_gram54
private theorem box21980_12_gram52_checked : box21980_12_gram52.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram50_right = true :=
  Tree.checkToFrom_split_eq box21980_12_gram52_run box21980_12_gram52_left_eq box21980_12_gram52_right_eq box21980_12_gram53_checked box21980_12_gram54_checked

def box21980_12_gram50 : Tree 12 := .split 0 0x0 1 2 (93177805618394) box21980_12_gram51 box21980_12_gram52
private theorem box21980_12_gram50_checked : box21980_12_gram50.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram42_right = true :=
  Tree.checkToFrom_split_eq box21980_12_gram50_run box21980_12_gram50_left_eq box21980_12_gram50_right_eq box21980_12_gram51_checked box21980_12_gram52_checked

def box21980_12_gram42 : Tree 12 := .split 6 0x742073857032405154215021 1 6 (-100884545229846) box21980_12_gram43 box21980_12_gram50
private theorem box21980_12_gram42_checked : box21980_12_gram42.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram41_left = true :=
  Tree.checkToFrom_split_eq box21980_12_gram42_run box21980_12_gram42_left_eq box21980_12_gram42_right_eq box21980_12_gram43_checked box21980_12_gram50_checked

private def box21980_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram41_right.bind (run row21980Orientation.signs 20 0x6372a132713250212130712032107385753253212130742032107385703240515321502121303210))).map Grid.toRows)
private def box21980_12_gram55_run0 : Option (Grid 12) := box21980_12_gram55_run0Rows.map Grid.ofRows
private theorem box21980_12_gram55_run0_eq : (box21980_12_gram41_right.bind (run row21980Orientation.signs 20 0x6372a132713250212130712032107385753253212130742032107385703240515321502121303210)) = box21980_12_gram55_run0 := by decide +kernel

private theorem box21980_12_gram55_run : box21980_12_gram41_right.bind (run row21980Orientation.signs 20 0x6372a132713250212130712032107385753253212130742032107385703240515321502121303210) = box21980_12_gram55_run0 :=
  box21980_12_gram55_run0_eq

private def box21980_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram55_run0 0 0 1 6 (-100884545229846) false).map Grid.toRows)
private def box21980_12_gram55_left : Option (Grid 12) := box21980_12_gram55_leftRows.map Grid.ofRows
private theorem box21980_12_gram55_left_eq : splitChild? row21980Orientation.signs box21980_12_gram55_run0 0 0 1 6 (-100884545229846) false = box21980_12_gram55_left := by decide +kernel

private def box21980_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram55_run0 0 0 1 6 (-100884545229846) true).map Grid.toRows)
private def box21980_12_gram55_right : Option (Grid 12) := box21980_12_gram55_rightRows.map Grid.ofRows
private theorem box21980_12_gram55_right_eq : splitChild? row21980Orientation.signs box21980_12_gram55_run0 0 0 1 6 (-100884545229846) true = box21980_12_gram55_right := by decide +kernel

private def box21980_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram55_left.bind (run row21980Orientation.signs 32 0x40b9b4a5b065904394614361654194b0b69054bab06591649163904394b0b690b49063b9b096b06590439461b36194b0b690b096b06591649043946194b0b690b0659164904394b0b690b065b690b065b690b065b6939043b352b0529461b2514051b64154319460b1a59163a142546143614261603165216321))).map Grid.toRows)
private def box21980_12_gram56_run0 : Option (Grid 12) := box21980_12_gram56_run0Rows.map Grid.ofRows
private theorem box21980_12_gram56_run0_eq : (box21980_12_gram55_left.bind (run row21980Orientation.signs 32 0x40b9b4a5b065904394614361654194b0b69054bab06591649163904394b0b690b49063b9b096b06590439461b36194b0b690b096b06591649043946194b0b690b0659164904394b0b690b065b690b065b690b065b6939043b352b0529461b2514051b64154319460b1a59163a142546143614261603165216321)) = box21980_12_gram56_run0 := by decide +kernel

private def box21980_12_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram56_run0.bind (run row21980Orientation.signs 29 0x40b9b4a5b065904394614361654194b0b69054bab06591649163904394b0b690b49063b9b096b06590439461b36194b0b690b096b06591649043))).map Grid.toRows)
private def box21980_12_gram56_run32 : Option (Grid 12) := box21980_12_gram56_run32Rows.map Grid.ofRows
private theorem box21980_12_gram56_run32_eq : (box21980_12_gram56_run0.bind (run row21980Orientation.signs 29 0x40b9b4a5b065904394614361654194b0b69054bab06591649163904394b0b690b49063b9b096b06590439461b36194b0b690b096b06591649043)) = box21980_12_gram56_run32 := by decide +kernel

private theorem box21980_12_gram56_run : box21980_12_gram55_left.bind (run row21980Orientation.signs 61 0x40b9b4a5b065904394614361654194b0b69054bab06591649163904394b0b690b49063b9b096b06590439461b36194b0b690b096b06591649043946194b0b690b0659164904394b0b690b065b690b065b690b065b6939043b352b0529461b2514051b64154319460b1a59163a142546143614261603165216321) = box21980_12_gram56_run32 :=
  run_from_eq row21980Orientation.signs 32 29 0x40b9b4a5b065904394614361654194b0b69054bab06591649163904394b0b690b49063b9b096b06590439461b36194b0b690b096b06591649043946194b0b690b0659164904394b0b690b065b690b065b690b065b6939043b352b0529461b2514051b64154319460b1a59163a142546143614261603165216321 box21980_12_gram56_run0_eq (box21980_12_gram56_run32_eq)

def box21980_12_gram56 : Tree 12 := .close 61 0x40b9b4a5b065904394614361654194b0b69054bab06591649163904394b0b690b49063b9b096b06590439461b36194b0b690b096b06591649043946194b0b690b0659164904394b0b690b065b690b065b690b065b6939043b352b0529461b2514051b64154319460b1a59163a142546143614261603165216321
private theorem box21980_12_gram56_checked : box21980_12_gram56.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram55_left = true :=
  Tree.checkToFrom_close_eq box21980_12_gram56_run (by decide +kernel)

private def box21980_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram55_right.bind (run row21980Orientation.signs 8 0x9460a142405154214276746143616031))).map Grid.toRows)
private def box21980_12_gram57_run0 : Option (Grid 12) := box21980_12_gram57_run0Rows.map Grid.ofRows
private theorem box21980_12_gram57_run0_eq : (box21980_12_gram55_right.bind (run row21980Orientation.signs 8 0x9460a142405154214276746143616031)) = box21980_12_gram57_run0 := by decide +kernel

private theorem box21980_12_gram57_run : box21980_12_gram55_right.bind (run row21980Orientation.signs 8 0x9460a142405154214276746143616031) = box21980_12_gram57_run0 :=
  box21980_12_gram57_run0_eq

private def box21980_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram57_run0 0 0 1 2 (101788808286212) false).map Grid.toRows)
private def box21980_12_gram57_left : Option (Grid 12) := box21980_12_gram57_leftRows.map Grid.ofRows
private theorem box21980_12_gram57_left_eq : splitChild? row21980Orientation.signs box21980_12_gram57_run0 0 0 1 2 (101788808286212) false = box21980_12_gram57_left := by decide +kernel

private def box21980_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram57_run0 0 0 1 2 (101788808286212) true).map Grid.toRows)
private def box21980_12_gram57_right : Option (Grid 12) := box21980_12_gram57_rightRows.map Grid.ofRows
private theorem box21980_12_gram57_right_eq : splitChild? row21980Orientation.signs box21980_12_gram57_run0 0 0 1 2 (101788808286212) true = box21980_12_gram57_right := by decide +kernel

private def box21980_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram57_left.bind (run row21980Orientation.signs 32 0x54ba5421b49094604276b065b0949043653274614361405194b0b690946063b9b4a5b0659043b3526532713254614361b2514051b64194b0b690946063b9b4a5b1a5b06590437362b352a142653254614361b2514051b64160315421b690946063b94276b4a5b1a5b065b6939043b352a142653274614361b251b64160315421946063b94276b4a5b1a56372b352a14271327461b2514051b64154214276b4a5b1a57385a13271327461542173215321502171203210))).map Grid.toRows)
private def box21980_12_gram58_run0 : Option (Grid 12) := box21980_12_gram58_run0Rows.map Grid.ofRows
private theorem box21980_12_gram58_run0_eq : (box21980_12_gram57_left.bind (run row21980Orientation.signs 32 0x54ba5421b49094604276b065b0949043653274614361405194b0b690946063b9b4a5b0659043b3526532713254614361b2514051b64194b0b690946063b9b4a5b1a5b06590437362b352a142653254614361b2514051b64160315421b690946063b94276b4a5b1a5b065b6939043b352a142653274614361b251b64160315421946063b94276b4a5b1a56372b352a14271327461b2514051b64154214276b4a5b1a57385a13271327461542173215321502171203210)) = box21980_12_gram58_run0 := by decide +kernel

private def box21980_12_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram58_run0.bind (run row21980Orientation.signs 32 0x54ba5421b49094604276b065b0949043653274614361405194b0b690946063b9b4a5b0659043b3526532713254614361b2514051b64194b0b690946063b9b4a5b1a5b06590437362b352a142653254614361b2514051b64160315421b690946063b94276b4a5b1a5b065b6939043b352a14265327461))).map Grid.toRows)
private def box21980_12_gram58_run32 : Option (Grid 12) := box21980_12_gram58_run32Rows.map Grid.ofRows
private theorem box21980_12_gram58_run32_eq : (box21980_12_gram58_run0.bind (run row21980Orientation.signs 32 0x54ba5421b49094604276b065b0949043653274614361405194b0b690946063b9b4a5b0659043b3526532713254614361b2514051b64194b0b690946063b9b4a5b1a5b06590437362b352a142653254614361b2514051b64160315421b690946063b94276b4a5b1a5b065b6939043b352a14265327461)) = box21980_12_gram58_run32 := by decide +kernel

private def box21980_12_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram58_run32.bind (run row21980Orientation.signs 27 0x54ba5421b49094604276b065b0949043653274614361405194b0b690946063b9b4a5b0659043b3526532713254614361b2514051b641))).map Grid.toRows)
private def box21980_12_gram58_run64 : Option (Grid 12) := box21980_12_gram58_run64Rows.map Grid.ofRows
private theorem box21980_12_gram58_run64_eq : (box21980_12_gram58_run32.bind (run row21980Orientation.signs 27 0x54ba5421b49094604276b065b0949043653274614361405194b0b690946063b9b4a5b0659043b3526532713254614361b2514051b641)) = box21980_12_gram58_run64 := by decide +kernel

private theorem box21980_12_gram58_run : box21980_12_gram57_left.bind (run row21980Orientation.signs 91 0x54ba5421b49094604276b065b0949043653274614361405194b0b690946063b9b4a5b0659043b3526532713254614361b2514051b64194b0b690946063b9b4a5b1a5b06590437362b352a142653254614361b2514051b64160315421b690946063b94276b4a5b1a5b065b6939043b352a142653274614361b251b64160315421946063b94276b4a5b1a56372b352a14271327461b2514051b64154214276b4a5b1a57385a13271327461542173215321502171203210) = box21980_12_gram58_run64 :=
  run_from_eq row21980Orientation.signs 32 59 0x54ba5421b49094604276b065b0949043653274614361405194b0b690946063b9b4a5b0659043b3526532713254614361b2514051b64194b0b690946063b9b4a5b1a5b06590437362b352a142653254614361b2514051b64160315421b690946063b94276b4a5b1a5b065b6939043b352a142653274614361b251b64160315421946063b94276b4a5b1a56372b352a14271327461b2514051b64154214276b4a5b1a57385a13271327461542173215321502171203210 box21980_12_gram58_run0_eq (run_from_eq row21980Orientation.signs 32 27 0x54ba5421b49094604276b065b0949043653274614361405194b0b690946063b9b4a5b0659043b3526532713254614361b2514051b64194b0b690946063b9b4a5b1a5b06590437362b352a142653254614361b2514051b64160315421b690946063b94276b4a5b1a5b065b6939043b352a14265327461 box21980_12_gram58_run32_eq (box21980_12_gram58_run64_eq))

def box21980_12_gram58 : Tree 12 := .close 91 0x54ba5421b49094604276b065b0949043653274614361405194b0b690946063b9b4a5b0659043b3526532713254614361b2514051b64194b0b690946063b9b4a5b1a5b06590437362b352a142653254614361b2514051b64160315421b690946063b94276b4a5b1a5b065b6939043b352a142653274614361b251b64160315421946063b94276b4a5b1a56372b352a14271327461b2514051b64154214276b4a5b1a57385a13271327461542173215321502171203210
private theorem box21980_12_gram58_checked : box21980_12_gram58.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram57_left = true :=
  Tree.checkToFrom_close_eq box21980_12_gram58_run (by decide +kernel)

private def box21980_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram57_right.bind (run row21980Orientation.signs 32 0xb490946040b9b4a5b065b09490436532546143614051543154214321502194b0b690b4909460321063b94276b4a5b065b69390436372b352653274614361b2514051b641542173215321432194b0946021307120321063b94276b4a5b1a5b065b69390436372b352a1426532a132713274614361b2514051b64165215421732153214321502194602130712032104276b4a5b1a5738590436372a1427532a13271327461405154216321532143215021213071203210))).map Grid.toRows)
private def box21980_12_gram59_run0 : Option (Grid 12) := box21980_12_gram59_run0Rows.map Grid.ofRows
private theorem box21980_12_gram59_run0_eq : (box21980_12_gram57_right.bind (run row21980Orientation.signs 32 0xb490946040b9b4a5b065b09490436532546143614051543154214321502194b0b690b4909460321063b94276b4a5b065b69390436372b352653274614361b2514051b641542173215321432194b0946021307120321063b94276b4a5b1a5b065b69390436372b352a1426532a132713274614361b2514051b64165215421732153214321502194602130712032104276b4a5b1a5738590436372a1427532a13271327461405154216321532143215021213071203210)) = box21980_12_gram59_run0 := by decide +kernel

private def box21980_12_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram59_run0.bind (run row21980Orientation.signs 32 0xb490946040b9b4a5b065b09490436532546143614051543154214321502194b0b690b4909460321063b94276b4a5b065b69390436372b352653274614361b2514051b641542173215321432194b0946021307120321063b94276b4a5b1a5b065b69390436372b352a1426532a132713274614361b251))).map Grid.toRows)
private def box21980_12_gram59_run32 : Option (Grid 12) := box21980_12_gram59_run32Rows.map Grid.ofRows
private theorem box21980_12_gram59_run32_eq : (box21980_12_gram59_run0.bind (run row21980Orientation.signs 32 0xb490946040b9b4a5b065b09490436532546143614051543154214321502194b0b690b4909460321063b94276b4a5b065b69390436372b352653274614361b2514051b641542173215321432194b0946021307120321063b94276b4a5b1a5b065b69390436372b352a1426532a132713274614361b251)) = box21980_12_gram59_run32 := by decide +kernel

private def box21980_12_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram59_run32.bind (run row21980Orientation.signs 27 0xb490946040b9b4a5b065b09490436532546143614051543154214321502194b0b690b4909460321063b94276b4a5b065b69390436372))).map Grid.toRows)
private def box21980_12_gram59_run64 : Option (Grid 12) := box21980_12_gram59_run64Rows.map Grid.ofRows
private theorem box21980_12_gram59_run64_eq : (box21980_12_gram59_run32.bind (run row21980Orientation.signs 27 0xb490946040b9b4a5b065b09490436532546143614051543154214321502194b0b690b4909460321063b94276b4a5b065b69390436372)) = box21980_12_gram59_run64 := by decide +kernel

private theorem box21980_12_gram59_run : box21980_12_gram57_right.bind (run row21980Orientation.signs 91 0xb490946040b9b4a5b065b09490436532546143614051543154214321502194b0b690b4909460321063b94276b4a5b065b69390436372b352653274614361b2514051b641542173215321432194b0946021307120321063b94276b4a5b1a5b065b69390436372b352a1426532a132713274614361b2514051b64165215421732153214321502194602130712032104276b4a5b1a5738590436372a1427532a13271327461405154216321532143215021213071203210) = box21980_12_gram59_run64 :=
  run_from_eq row21980Orientation.signs 32 59 0xb490946040b9b4a5b065b09490436532546143614051543154214321502194b0b690b4909460321063b94276b4a5b065b69390436372b352653274614361b2514051b641542173215321432194b0946021307120321063b94276b4a5b1a5b065b69390436372b352a1426532a132713274614361b2514051b64165215421732153214321502194602130712032104276b4a5b1a5738590436372a1427532a13271327461405154216321532143215021213071203210 box21980_12_gram59_run0_eq (run_from_eq row21980Orientation.signs 32 27 0xb490946040b9b4a5b065b09490436532546143614051543154214321502194b0b690b4909460321063b94276b4a5b065b69390436372b352653274614361b2514051b641542173215321432194b0946021307120321063b94276b4a5b1a5b065b69390436372b352a1426532a132713274614361b251 box21980_12_gram59_run32_eq (box21980_12_gram59_run64_eq))

def box21980_12_gram59 : Tree 12 := .close 91 0xb490946040b9b4a5b065b09490436532546143614051543154214321502194b0b690b4909460321063b94276b4a5b065b69390436372b352653274614361b2514051b641542173215321432194b0946021307120321063b94276b4a5b1a5b065b69390436372b352a1426532a132713274614361b2514051b64165215421732153214321502194602130712032104276b4a5b1a5738590436372a1427532a13271327461405154216321532143215021213071203210
private theorem box21980_12_gram59_checked : box21980_12_gram59.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram57_right = true :=
  Tree.checkToFrom_close_eq box21980_12_gram59_run (by decide +kernel)

def box21980_12_gram57 : Tree 12 := .split 8 0x9460a142405154214276746143616031 1 2 (101788808286212) box21980_12_gram58 box21980_12_gram59
private theorem box21980_12_gram57_checked : box21980_12_gram57.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram55_right = true :=
  Tree.checkToFrom_split_eq box21980_12_gram57_run box21980_12_gram57_left_eq box21980_12_gram57_right_eq box21980_12_gram58_checked box21980_12_gram59_checked

def box21980_12_gram55 : Tree 12 := .split 20 0x6372a132713250212130712032107385753253212130742032107385703240515321502121303210 1 6 (-100884545229846) box21980_12_gram56 box21980_12_gram57
private theorem box21980_12_gram55_checked : box21980_12_gram55.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram41_right = true :=
  Tree.checkToFrom_split_eq box21980_12_gram55_run box21980_12_gram55_left_eq box21980_12_gram55_right_eq box21980_12_gram56_checked box21980_12_gram57_checked

def box21980_12_gram41 : Tree 12 := .split 0 0x0 1 2 (98152901341856) box21980_12_gram42 box21980_12_gram55
theorem box21980_12_gram41_checked : box21980_12_gram41.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram33_right = true :=
  Tree.checkToFrom_split_eq box21980_12_gram41_run box21980_12_gram41_left_eq box21980_12_gram41_right_eq box21980_12_gram42_checked box21980_12_gram55_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
