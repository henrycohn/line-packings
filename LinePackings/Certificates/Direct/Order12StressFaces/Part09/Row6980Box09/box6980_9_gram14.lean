module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box09.Bounds

/-! # Gram checks for row 6980 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram13_left.bind (run row6980Orientation.signs 2 0x64314031))).map Grid.toRows)
private def box6980_9_gram14_run0 : Option (Grid 12) := box6980_9_gram14_run0Rows.map Grid.ofRows
private theorem box6980_9_gram14_run0_eq : (box6980_9_gram13_left.bind (run row6980Orientation.signs 2 0x64314031)) = box6980_9_gram14_run0 := by decide +kernel

private theorem box6980_9_gram14_run : box6980_9_gram13_left.bind (run row6980Orientation.signs 2 0x64314031) = box6980_9_gram14_run0 :=
  box6980_9_gram14_run0_eq

private def box6980_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram14_run0 0 0 1 5 (-8310524459748) false).map Grid.toRows)
private def box6980_9_gram14_left : Option (Grid 12) := box6980_9_gram14_leftRows.map Grid.ofRows
private theorem box6980_9_gram14_left_eq : splitChild? row6980Orientation.signs box6980_9_gram14_run0 0 0 1 5 (-8310524459748) false = box6980_9_gram14_left := by decide +kernel

private def box6980_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram14_run0 0 0 1 5 (-8310524459748) true).map Grid.toRows)
private def box6980_9_gram14_right : Option (Grid 12) := box6980_9_gram14_rightRows.map Grid.ofRows
private theorem box6980_9_gram14_right_eq : splitChild? row6980Orientation.signs box6980_9_gram14_run0 0 0 1 5 (-8310524459748) true = box6980_9_gram14_right := by decide +kernel

private def box6980_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram14_left.bind (run row6980Orientation.signs 3 0x4210a1745361))).map Grid.toRows)
private def box6980_9_gram15_run0 : Option (Grid 12) := box6980_9_gram15_run0Rows.map Grid.ofRows
private theorem box6980_9_gram15_run0_eq : (box6980_9_gram14_left.bind (run row6980Orientation.signs 3 0x4210a1745361)) = box6980_9_gram15_run0 := by decide +kernel

private theorem box6980_9_gram15_run : box6980_9_gram14_left.bind (run row6980Orientation.signs 3 0x4210a1745361) = box6980_9_gram15_run0 :=
  box6980_9_gram15_run0_eq

private def box6980_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram15_run0 0 0 3 5 (-102932177941807) false).map Grid.toRows)
private def box6980_9_gram15_left : Option (Grid 12) := box6980_9_gram15_leftRows.map Grid.ofRows
private theorem box6980_9_gram15_left_eq : splitChild? row6980Orientation.signs box6980_9_gram15_run0 0 0 3 5 (-102932177941807) false = box6980_9_gram15_left := by decide +kernel

private def box6980_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram15_run0 0 0 3 5 (-102932177941807) true).map Grid.toRows)
private def box6980_9_gram15_right : Option (Grid 12) := box6980_9_gram15_rightRows.map Grid.ofRows
private theorem box6980_9_gram15_right_eq : splitChild? row6980Orientation.signs box6980_9_gram15_run0 0 0 3 5 (-102932177941807) true = box6980_9_gram15_right := by decide +kernel

private def box6980_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram15_left.bind (run row6980Orientation.signs 8 0xb15454939543b5a154a19381a5715471b451b430958653865186a17696857685b365b1658165b065b1a4a1747683718360838673876371638753765361539172b562b062b15274a121705410b58695865386928651865086b376a1769785968576857285a67582658165a174768365837483718370836083867387637163706387536153a57153617651653150317183516387536153))).map Grid.toRows)
private def box6980_9_gram16_run0 : Option (Grid 12) := box6980_9_gram16_run0Rows.map Grid.ofRows
private theorem box6980_9_gram16_run0_eq : (box6980_9_gram15_left.bind (run row6980Orientation.signs 8 0xb15454939543b5a154a19381a5715471b451b430958653865186a17696857685b365b1658165b065b1a4a1747683718360838673876371638753765361539172b562b062b15274a121705410b58695865386928651865086b376a1769785968576857285a67582658165a174768365837483718370836083867387637163706387536153a57153617651653150317183516387536153)) = box6980_9_gram16_run0 := by decide +kernel

private def box6980_9_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram16_run0.bind (run row6980Orientation.signs 8 0xb15454939543b5a154a19381a5715471b451b430958653865186a17696857685b365b1658165b065b1a4a1747683718360838673876371638753765361539172b562b062b15274a121705410b58695865386928651865086b376a1769785968576857285a67582658165a174768365837483718370836083867387637163706387536153a571))).map Grid.toRows)
private def box6980_9_gram16_run8 : Option (Grid 12) := box6980_9_gram16_run8Rows.map Grid.ofRows
private theorem box6980_9_gram16_run8_eq : (box6980_9_gram16_run0.bind (run row6980Orientation.signs 8 0xb15454939543b5a154a19381a5715471b451b430958653865186a17696857685b365b1658165b065b1a4a1747683718360838673876371638753765361539172b562b062b15274a121705410b58695865386928651865086b376a1769785968576857285a67582658165a174768365837483718370836083867387637163706387536153a571)) = box6980_9_gram16_run8 := by decide +kernel

private def box6980_9_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram16_run8.bind (run row6980Orientation.signs 8 0xb15454939543b5a154a19381a5715471b451b430958653865186a17696857685b365b1658165b065b1a4a1747683718360838673876371638753765361539172b562b062b15274a121705410b58695865386928651865086b376a1769785968576857285a67582658165a17476836583748371837083))).map Grid.toRows)
private def box6980_9_gram16_run16 : Option (Grid 12) := box6980_9_gram16_run16Rows.map Grid.ofRows
private theorem box6980_9_gram16_run16_eq : (box6980_9_gram16_run8.bind (run row6980Orientation.signs 8 0xb15454939543b5a154a19381a5715471b451b430958653865186a17696857685b365b1658165b065b1a4a1747683718360838673876371638753765361539172b562b062b15274a121705410b58695865386928651865086b376a1769785968576857285a67582658165a17476836583748371837083)) = box6980_9_gram16_run16 := by decide +kernel

private def box6980_9_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram16_run16.bind (run row6980Orientation.signs 8 0xb15454939543b5a154a19381a5715471b451b430958653865186a17696857685b365b1658165b065b1a4a1747683718360838673876371638753765361539172b562b062b15274a121705410b58695865386928651865086b376a1769785968576857285a675))).map Grid.toRows)
private def box6980_9_gram16_run24 : Option (Grid 12) := box6980_9_gram16_run24Rows.map Grid.ofRows
private theorem box6980_9_gram16_run24_eq : (box6980_9_gram16_run16.bind (run row6980Orientation.signs 8 0xb15454939543b5a154a19381a5715471b451b430958653865186a17696857685b365b1658165b065b1a4a1747683718360838673876371638753765361539172b562b062b15274a121705410b58695865386928651865086b376a1769785968576857285a675)) = box6980_9_gram16_run24 := by decide +kernel

private def box6980_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram16_run24.bind (run row6980Orientation.signs 8 0xb15454939543b5a154a19381a5715471b451b430958653865186a17696857685b365b1658165b065b1a4a1747683718360838673876371638753765361539172b562b062b15274a121705410b5869586538692865186))).map Grid.toRows)
private def box6980_9_gram16_run32 : Option (Grid 12) := box6980_9_gram16_run32Rows.map Grid.ofRows
private theorem box6980_9_gram16_run32_eq : (box6980_9_gram16_run24.bind (run row6980Orientation.signs 8 0xb15454939543b5a154a19381a5715471b451b430958653865186a17696857685b365b1658165b065b1a4a1747683718360838673876371638753765361539172b562b062b15274a121705410b5869586538692865186)) = box6980_9_gram16_run32 := by decide +kernel

private def box6980_9_gram16_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram16_run32.bind (run row6980Orientation.signs 8 0xb15454939543b5a154a19381a5715471b451b430958653865186a17696857685b365b1658165b065b1a4a1747683718360838673876371638753765361539172b562b062b152))).map Grid.toRows)
private def box6980_9_gram16_run40 : Option (Grid 12) := box6980_9_gram16_run40Rows.map Grid.ofRows
private theorem box6980_9_gram16_run40_eq : (box6980_9_gram16_run32.bind (run row6980Orientation.signs 8 0xb15454939543b5a154a19381a5715471b451b430958653865186a17696857685b365b1658165b065b1a4a1747683718360838673876371638753765361539172b562b062b152)) = box6980_9_gram16_run40 := by decide +kernel

private def box6980_9_gram16_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram16_run40.bind (run row6980Orientation.signs 8 0xb15454939543b5a154a19381a5715471b451b430958653865186a17696857685b365b1658165b065b1a4a17476837183608386738763))).map Grid.toRows)
private def box6980_9_gram16_run48 : Option (Grid 12) := box6980_9_gram16_run48Rows.map Grid.ofRows
private theorem box6980_9_gram16_run48_eq : (box6980_9_gram16_run40.bind (run row6980Orientation.signs 8 0xb15454939543b5a154a19381a5715471b451b430958653865186a17696857685b365b1658165b065b1a4a17476837183608386738763)) = box6980_9_gram16_run48 := by decide +kernel

private def box6980_9_gram16_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram16_run48.bind (run row6980Orientation.signs 8 0xb15454939543b5a154a19381a5715471b451b430958653865186a17696857685b365b1658165))).map Grid.toRows)
private def box6980_9_gram16_run56 : Option (Grid 12) := box6980_9_gram16_run56Rows.map Grid.ofRows
private theorem box6980_9_gram16_run56_eq : (box6980_9_gram16_run48.bind (run row6980Orientation.signs 8 0xb15454939543b5a154a19381a5715471b451b430958653865186a17696857685b365b1658165)) = box6980_9_gram16_run56 := by decide +kernel

private def box6980_9_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram16_run56.bind (run row6980Orientation.signs 8 0xb15454939543b5a154a19381a5715471b451b4309586))).map Grid.toRows)
private def box6980_9_gram16_run64 : Option (Grid 12) := box6980_9_gram16_run64Rows.map Grid.ofRows
private theorem box6980_9_gram16_run64_eq : (box6980_9_gram16_run56.bind (run row6980Orientation.signs 8 0xb15454939543b5a154a19381a5715471b451b4309586)) = box6980_9_gram16_run64 := by decide +kernel

private def box6980_9_gram16_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram16_run64.bind (run row6980Orientation.signs 3 0xb15454939543))).map Grid.toRows)
private def box6980_9_gram16_run72 : Option (Grid 12) := box6980_9_gram16_run72Rows.map Grid.ofRows
private theorem box6980_9_gram16_run72_eq : (box6980_9_gram16_run64.bind (run row6980Orientation.signs 3 0xb15454939543)) = box6980_9_gram16_run72 := by decide +kernel

private theorem box6980_9_gram16_run : box6980_9_gram15_left.bind (run row6980Orientation.signs 75 0xb15454939543b5a154a19381a5715471b451b430958653865186a17696857685b365b1658165b065b1a4a1747683718360838673876371638753765361539172b562b062b15274a121705410b58695865386928651865086b376a1769785968576857285a67582658165a174768365837483718370836083867387637163706387536153a57153617651653150317183516387536153) = box6980_9_gram16_run72 :=
  run_from_eq row6980Orientation.signs 8 67 0xb15454939543b5a154a19381a5715471b451b430958653865186a17696857685b365b1658165b065b1a4a1747683718360838673876371638753765361539172b562b062b15274a121705410b58695865386928651865086b376a1769785968576857285a67582658165a174768365837483718370836083867387637163706387536153a57153617651653150317183516387536153 box6980_9_gram16_run0_eq (run_from_eq row6980Orientation.signs 8 59 0xb15454939543b5a154a19381a5715471b451b430958653865186a17696857685b365b1658165b065b1a4a1747683718360838673876371638753765361539172b562b062b15274a121705410b58695865386928651865086b376a1769785968576857285a67582658165a174768365837483718370836083867387637163706387536153a571 box6980_9_gram16_run8_eq (run_from_eq row6980Orientation.signs 8 51 0xb15454939543b5a154a19381a5715471b451b430958653865186a17696857685b365b1658165b065b1a4a1747683718360838673876371638753765361539172b562b062b15274a121705410b58695865386928651865086b376a1769785968576857285a67582658165a17476836583748371837083 box6980_9_gram16_run16_eq (run_from_eq row6980Orientation.signs 8 43 0xb15454939543b5a154a19381a5715471b451b430958653865186a17696857685b365b1658165b065b1a4a1747683718360838673876371638753765361539172b562b062b15274a121705410b58695865386928651865086b376a1769785968576857285a675 box6980_9_gram16_run24_eq (run_from_eq row6980Orientation.signs 8 35 0xb15454939543b5a154a19381a5715471b451b430958653865186a17696857685b365b1658165b065b1a4a1747683718360838673876371638753765361539172b562b062b15274a121705410b5869586538692865186 box6980_9_gram16_run32_eq (run_from_eq row6980Orientation.signs 8 27 0xb15454939543b5a154a19381a5715471b451b430958653865186a17696857685b365b1658165b065b1a4a1747683718360838673876371638753765361539172b562b062b152 box6980_9_gram16_run40_eq (run_from_eq row6980Orientation.signs 8 19 0xb15454939543b5a154a19381a5715471b451b430958653865186a17696857685b365b1658165b065b1a4a17476837183608386738763 box6980_9_gram16_run48_eq (run_from_eq row6980Orientation.signs 8 11 0xb15454939543b5a154a19381a5715471b451b430958653865186a17696857685b365b1658165 box6980_9_gram16_run56_eq (run_from_eq row6980Orientation.signs 8 3 0xb15454939543b5a154a19381a5715471b451b4309586 box6980_9_gram16_run64_eq (box6980_9_gram16_run72_eq)))))))))

def box6980_9_gram16 : Tree 12 := .close 75 0xb15454939543b5a154a19381a5715471b451b430958653865186a17696857685b365b1658165b065b1a4a1747683718360838673876371638753765361539172b562b062b15274a121705410b58695865386928651865086b376a1769785968576857285a67582658165a174768365837483718370836083867387637163706387536153a57153617651653150317183516387536153
private theorem box6980_9_gram16_checked : box6980_9_gram16.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box6980_9_gram16_run (by decide +kernel)

private def box6980_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram15_right.bind (run row6980Orientation.signs 8 0xb062b28692868270725142702170748360838673706376518431875381536153))).map Grid.toRows)
private def box6980_9_gram17_run0 : Option (Grid 12) := box6980_9_gram17_run0Rows.map Grid.ofRows
private theorem box6980_9_gram17_run0_eq : (box6980_9_gram15_right.bind (run row6980Orientation.signs 8 0xb062b28692868270725142702170748360838673706376518431875381536153)) = box6980_9_gram17_run0 := by decide +kernel

private def box6980_9_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram17_run0.bind (run row6980Orientation.signs 8 0xb062b286928682707251427021707483))).map Grid.toRows)
private def box6980_9_gram17_run8 : Option (Grid 12) := box6980_9_gram17_run8Rows.map Grid.ofRows
private theorem box6980_9_gram17_run8_eq : (box6980_9_gram17_run0.bind (run row6980Orientation.signs 8 0xb062b286928682707251427021707483)) = box6980_9_gram17_run8 := by decide +kernel

private theorem box6980_9_gram17_run : box6980_9_gram15_right.bind (run row6980Orientation.signs 16 0xb062b28692868270725142702170748360838673706376518431875381536153) = box6980_9_gram17_run8 :=
  run_from_eq row6980Orientation.signs 8 8 0xb062b28692868270725142702170748360838673706376518431875381536153 box6980_9_gram17_run0_eq (box6980_9_gram17_run8_eq)

private def box6980_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram17_run8 0 0 3 4 (45885312588718) false).map Grid.toRows)
private def box6980_9_gram17_left : Option (Grid 12) := box6980_9_gram17_leftRows.map Grid.ofRows
private theorem box6980_9_gram17_left_eq : splitChild? row6980Orientation.signs box6980_9_gram17_run8 0 0 3 4 (45885312588718) false = box6980_9_gram17_left := by decide +kernel

private def box6980_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram17_run8 0 0 3 4 (45885312588718) true).map Grid.toRows)
private def box6980_9_gram17_right : Option (Grid 12) := box6980_9_gram17_rightRows.map Grid.ofRows
private theorem box6980_9_gram17_right_eq : splitChild? row6980Orientation.signs box6980_9_gram17_run8 0 0 3 4 (45885312588718) true = box6980_9_gram17_right := by decide +kernel

private def box6980_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram17_left.bind (run row6980Orientation.signs 1 0x4031))).map Grid.toRows)
private def box6980_9_gram18_run0 : Option (Grid 12) := box6980_9_gram18_run0Rows.map Grid.ofRows
private theorem box6980_9_gram18_run0_eq : (box6980_9_gram17_left.bind (run row6980Orientation.signs 1 0x4031)) = box6980_9_gram18_run0 := by decide +kernel

private theorem box6980_9_gram18_run : box6980_9_gram17_left.bind (run row6980Orientation.signs 1 0x4031) = box6980_9_gram18_run0 :=
  box6980_9_gram18_run0_eq

private def box6980_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram18_run0 0 0 1 5 (-22146114117548) false).map Grid.toRows)
private def box6980_9_gram18_left : Option (Grid 12) := box6980_9_gram18_leftRows.map Grid.ofRows
private theorem box6980_9_gram18_left_eq : splitChild? row6980Orientation.signs box6980_9_gram18_run0 0 0 1 5 (-22146114117548) false = box6980_9_gram18_left := by decide +kernel

private def box6980_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram18_run0 0 0 1 5 (-22146114117548) true).map Grid.toRows)
private def box6980_9_gram18_right : Option (Grid 12) := box6980_9_gram18_rightRows.map Grid.ofRows
private theorem box6980_9_gram18_right_eq : splitChild? row6980Orientation.signs box6980_9_gram18_run0 0 0 1 5 (-22146114117548) true = box6980_9_gram18_right := by decide +kernel

private theorem box6980_9_gram19_run : box6980_9_gram18_left.bind (run row6980Orientation.signs 0 0x0) = box6980_9_gram18_left :=
  run_from_zero row6980Orientation.signs 0 box6980_9_gram18_left

private def box6980_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram18_left 0 0 3 5 (-90393143993211) false).map Grid.toRows)
private def box6980_9_gram19_left : Option (Grid 12) := box6980_9_gram19_leftRows.map Grid.ofRows
private theorem box6980_9_gram19_left_eq : splitChild? row6980Orientation.signs box6980_9_gram18_left 0 0 3 5 (-90393143993211) false = box6980_9_gram19_left := by decide +kernel

private def box6980_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram18_left 0 0 3 5 (-90393143993211) true).map Grid.toRows)
private def box6980_9_gram19_right : Option (Grid 12) := box6980_9_gram19_rightRows.map Grid.ofRows
private theorem box6980_9_gram19_right_eq : splitChild? row6980Orientation.signs box6980_9_gram18_left 0 0 3 5 (-90393143993211) true = box6980_9_gram19_right := by decide +kernel

private def box6980_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram19_left.bind (run row6980Orientation.signs 8 0xb2a1b261b165b1a4a17474a2a172b562b162b432a271427172513251652174a02170b1a842a7a2b6b586b286a086b376a174a172a071a65176517251652174a0a87082702170a2b6b286a086a1747183608386737063a571a071a65176517251a870a27082702170a8758175a1747483718370636153a571a07176517251a0518431743180315031652121708175a1747483718351838753))).map Grid.toRows)
private def box6980_9_gram20_run0 : Option (Grid 12) := box6980_9_gram20_run0Rows.map Grid.ofRows
private theorem box6980_9_gram20_run0_eq : (box6980_9_gram19_left.bind (run row6980Orientation.signs 8 0xb2a1b261b165b1a4a17474a2a172b562b162b432a271427172513251652174a02170b1a842a7a2b6b586b286a086b376a174a172a071a65176517251652174a0a87082702170a2b6b286a086a1747183608386737063a571a071a65176517251a870a27082702170a8758175a1747483718370636153a571a07176517251a0518431743180315031652121708175a1747483718351838753)) = box6980_9_gram20_run0 := by decide +kernel

private def box6980_9_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram20_run0.bind (run row6980Orientation.signs 8 0xb2a1b261b165b1a4a17474a2a172b562b162b432a271427172513251652174a02170b1a842a7a2b6b586b286a086b376a174a172a071a65176517251652174a0a87082702170a2b6b286a086a1747183608386737063a571a071a65176517251a870a27082702170a8758175a1747483718370636153a571a07176517251a0518431743180315031))).map Grid.toRows)
private def box6980_9_gram20_run8 : Option (Grid 12) := box6980_9_gram20_run8Rows.map Grid.ofRows
private theorem box6980_9_gram20_run8_eq : (box6980_9_gram20_run0.bind (run row6980Orientation.signs 8 0xb2a1b261b165b1a4a17474a2a172b562b162b432a271427172513251652174a02170b1a842a7a2b6b586b286a086b376a174a172a071a65176517251652174a0a87082702170a2b6b286a086a1747183608386737063a571a071a65176517251a870a27082702170a8758175a1747483718370636153a571a07176517251a0518431743180315031)) = box6980_9_gram20_run8 := by decide +kernel

private def box6980_9_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram20_run8.bind (run row6980Orientation.signs 8 0xb2a1b261b165b1a4a17474a2a172b562b162b432a271427172513251652174a02170b1a842a7a2b6b586b286a086b376a174a172a071a65176517251652174a0a87082702170a2b6b286a086a1747183608386737063a571a071a65176517251a870a27082702170a8758175a1747483718370636153a571))).map Grid.toRows)
private def box6980_9_gram20_run16 : Option (Grid 12) := box6980_9_gram20_run16Rows.map Grid.ofRows
private theorem box6980_9_gram20_run16_eq : (box6980_9_gram20_run8.bind (run row6980Orientation.signs 8 0xb2a1b261b165b1a4a17474a2a172b562b162b432a271427172513251652174a02170b1a842a7a2b6b586b286a086b376a174a172a071a65176517251652174a0a87082702170a2b6b286a086a1747183608386737063a571a071a65176517251a870a27082702170a8758175a1747483718370636153a571)) = box6980_9_gram20_run16 := by decide +kernel

private def box6980_9_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram20_run16.bind (run row6980Orientation.signs 8 0xb2a1b261b165b1a4a17474a2a172b562b162b432a271427172513251652174a02170b1a842a7a2b6b586b286a086b376a174a172a071a65176517251652174a0a87082702170a2b6b286a086a1747183608386737063a571a071a65176517251a870a27082702170))).map Grid.toRows)
private def box6980_9_gram20_run24 : Option (Grid 12) := box6980_9_gram20_run24Rows.map Grid.ofRows
private theorem box6980_9_gram20_run24_eq : (box6980_9_gram20_run16.bind (run row6980Orientation.signs 8 0xb2a1b261b165b1a4a17474a2a172b562b162b432a271427172513251652174a02170b1a842a7a2b6b586b286a086b376a174a172a071a65176517251652174a0a87082702170a2b6b286a086a1747183608386737063a571a071a65176517251a870a27082702170)) = box6980_9_gram20_run24 := by decide +kernel

private def box6980_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram20_run24.bind (run row6980Orientation.signs 8 0xb2a1b261b165b1a4a17474a2a172b562b162b432a271427172513251652174a02170b1a842a7a2b6b586b286a086b376a174a172a071a65176517251652174a0a87082702170a2b6b286a086a1747183608386737063a571))).map Grid.toRows)
private def box6980_9_gram20_run32 : Option (Grid 12) := box6980_9_gram20_run32Rows.map Grid.ofRows
private theorem box6980_9_gram20_run32_eq : (box6980_9_gram20_run24.bind (run row6980Orientation.signs 8 0xb2a1b261b165b1a4a17474a2a172b562b162b432a271427172513251652174a02170b1a842a7a2b6b586b286a086b376a174a172a071a65176517251652174a0a87082702170a2b6b286a086a1747183608386737063a571)) = box6980_9_gram20_run32 := by decide +kernel

private def box6980_9_gram20_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram20_run32.bind (run row6980Orientation.signs 8 0xb2a1b261b165b1a4a17474a2a172b562b162b432a271427172513251652174a02170b1a842a7a2b6b586b286a086b376a174a172a071a65176517251652174a0a87082702170a2b6))).map Grid.toRows)
private def box6980_9_gram20_run40 : Option (Grid 12) := box6980_9_gram20_run40Rows.map Grid.ofRows
private theorem box6980_9_gram20_run40_eq : (box6980_9_gram20_run32.bind (run row6980Orientation.signs 8 0xb2a1b261b165b1a4a17474a2a172b562b162b432a271427172513251652174a02170b1a842a7a2b6b586b286a086b376a174a172a071a65176517251652174a0a87082702170a2b6)) = box6980_9_gram20_run40 := by decide +kernel

private def box6980_9_gram20_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram20_run40.bind (run row6980Orientation.signs 8 0xb2a1b261b165b1a4a17474a2a172b562b162b432a271427172513251652174a02170b1a842a7a2b6b586b286a086b376a174a172a071a651))).map Grid.toRows)
private def box6980_9_gram20_run48 : Option (Grid 12) := box6980_9_gram20_run48Rows.map Grid.ofRows
private theorem box6980_9_gram20_run48_eq : (box6980_9_gram20_run40.bind (run row6980Orientation.signs 8 0xb2a1b261b165b1a4a17474a2a172b562b162b432a271427172513251652174a02170b1a842a7a2b6b586b286a086b376a174a172a071a651)) = box6980_9_gram20_run48 := by decide +kernel

private def box6980_9_gram20_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram20_run48.bind (run row6980Orientation.signs 8 0xb2a1b261b165b1a4a17474a2a172b562b162b432a271427172513251652174a02170b1a842a7a2b6))).map Grid.toRows)
private def box6980_9_gram20_run56 : Option (Grid 12) := box6980_9_gram20_run56Rows.map Grid.ofRows
private theorem box6980_9_gram20_run56_eq : (box6980_9_gram20_run48.bind (run row6980Orientation.signs 8 0xb2a1b261b165b1a4a17474a2a172b562b162b432a271427172513251652174a02170b1a842a7a2b6)) = box6980_9_gram20_run56 := by decide +kernel

private def box6980_9_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram20_run56.bind (run row6980Orientation.signs 8 0xb2a1b261b165b1a4a17474a2a172b562b162b432a2714271))).map Grid.toRows)
private def box6980_9_gram20_run64 : Option (Grid 12) := box6980_9_gram20_run64Rows.map Grid.ofRows
private theorem box6980_9_gram20_run64_eq : (box6980_9_gram20_run56.bind (run row6980Orientation.signs 8 0xb2a1b261b165b1a4a17474a2a172b562b162b432a2714271)) = box6980_9_gram20_run64 := by decide +kernel

private def box6980_9_gram20_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram20_run64.bind (run row6980Orientation.signs 4 0xb2a1b261b165b1a4))).map Grid.toRows)
private def box6980_9_gram20_run72 : Option (Grid 12) := box6980_9_gram20_run72Rows.map Grid.ofRows
private theorem box6980_9_gram20_run72_eq : (box6980_9_gram20_run64.bind (run row6980Orientation.signs 4 0xb2a1b261b165b1a4)) = box6980_9_gram20_run72 := by decide +kernel

private theorem box6980_9_gram20_run : box6980_9_gram19_left.bind (run row6980Orientation.signs 76 0xb2a1b261b165b1a4a17474a2a172b562b162b432a271427172513251652174a02170b1a842a7a2b6b586b286a086b376a174a172a071a65176517251652174a0a87082702170a2b6b286a086a1747183608386737063a571a071a65176517251a870a27082702170a8758175a1747483718370636153a571a07176517251a0518431743180315031652121708175a1747483718351838753) = box6980_9_gram20_run72 :=
  run_from_eq row6980Orientation.signs 8 68 0xb2a1b261b165b1a4a17474a2a172b562b162b432a271427172513251652174a02170b1a842a7a2b6b586b286a086b376a174a172a071a65176517251652174a0a87082702170a2b6b286a086a1747183608386737063a571a071a65176517251a870a27082702170a8758175a1747483718370636153a571a07176517251a0518431743180315031652121708175a1747483718351838753 box6980_9_gram20_run0_eq (run_from_eq row6980Orientation.signs 8 60 0xb2a1b261b165b1a4a17474a2a172b562b162b432a271427172513251652174a02170b1a842a7a2b6b586b286a086b376a174a172a071a65176517251652174a0a87082702170a2b6b286a086a1747183608386737063a571a071a65176517251a870a27082702170a8758175a1747483718370636153a571a07176517251a0518431743180315031 box6980_9_gram20_run8_eq (run_from_eq row6980Orientation.signs 8 52 0xb2a1b261b165b1a4a17474a2a172b562b162b432a271427172513251652174a02170b1a842a7a2b6b586b286a086b376a174a172a071a65176517251652174a0a87082702170a2b6b286a086a1747183608386737063a571a071a65176517251a870a27082702170a8758175a1747483718370636153a571 box6980_9_gram20_run16_eq (run_from_eq row6980Orientation.signs 8 44 0xb2a1b261b165b1a4a17474a2a172b562b162b432a271427172513251652174a02170b1a842a7a2b6b586b286a086b376a174a172a071a65176517251652174a0a87082702170a2b6b286a086a1747183608386737063a571a071a65176517251a870a27082702170 box6980_9_gram20_run24_eq (run_from_eq row6980Orientation.signs 8 36 0xb2a1b261b165b1a4a17474a2a172b562b162b432a271427172513251652174a02170b1a842a7a2b6b586b286a086b376a174a172a071a65176517251652174a0a87082702170a2b6b286a086a1747183608386737063a571 box6980_9_gram20_run32_eq (run_from_eq row6980Orientation.signs 8 28 0xb2a1b261b165b1a4a17474a2a172b562b162b432a271427172513251652174a02170b1a842a7a2b6b586b286a086b376a174a172a071a65176517251652174a0a87082702170a2b6 box6980_9_gram20_run40_eq (run_from_eq row6980Orientation.signs 8 20 0xb2a1b261b165b1a4a17474a2a172b562b162b432a271427172513251652174a02170b1a842a7a2b6b586b286a086b376a174a172a071a651 box6980_9_gram20_run48_eq (run_from_eq row6980Orientation.signs 8 12 0xb2a1b261b165b1a4a17474a2a172b562b162b432a271427172513251652174a02170b1a842a7a2b6 box6980_9_gram20_run56_eq (run_from_eq row6980Orientation.signs 8 4 0xb2a1b261b165b1a4a17474a2a172b562b162b432a2714271 box6980_9_gram20_run64_eq (box6980_9_gram20_run72_eq)))))))))

def box6980_9_gram20 : Tree 12 := .close 76 0xb2a1b261b165b1a4a17474a2a172b562b162b432a271427172513251652174a02170b1a842a7a2b6b586b286a086b376a174a172a071a65176517251652174a0a87082702170a2b6b286a086a1747183608386737063a571a071a65176517251a870a27082702170a8758175a1747483718370636153a571a07176517251a0518431743180315031652121708175a1747483718351838753
private theorem box6980_9_gram20_checked : box6980_9_gram20.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box6980_9_gram20_run (by decide +kernel)

private def box6980_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram19_right.bind (run row6980Orientation.signs 8 0x72513251652121703210b286b376826576539143b562a57172516521a27082702170a174a07172512170725174318031742121704230b58671836083867370638753765381537153615360523251a0515031))).map Grid.toRows)
private def box6980_9_gram21_run0 : Option (Grid 12) := box6980_9_gram21_run0Rows.map Grid.ofRows
private theorem box6980_9_gram21_run0_eq : (box6980_9_gram19_right.bind (run row6980Orientation.signs 8 0x72513251652121703210b286b376826576539143b562a57172516521a27082702170a174a07172512170725174318031742121704230b58671836083867370638753765381537153615360523251a0515031)) = box6980_9_gram21_run0 := by decide +kernel

private def box6980_9_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram21_run0.bind (run row6980Orientation.signs 8 0x72513251652121703210b286b376826576539143b562a57172516521a27082702170a174a07172512170725174318031742121704230b58671836083867370638753))).map Grid.toRows)
private def box6980_9_gram21_run8 : Option (Grid 12) := box6980_9_gram21_run8Rows.map Grid.ofRows
private theorem box6980_9_gram21_run8_eq : (box6980_9_gram21_run0.bind (run row6980Orientation.signs 8 0x72513251652121703210b286b376826576539143b562a57172516521a27082702170a174a07172512170725174318031742121704230b58671836083867370638753)) = box6980_9_gram21_run8 := by decide +kernel

private def box6980_9_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram21_run8.bind (run row6980Orientation.signs 8 0x72513251652121703210b286b376826576539143b562a57172516521a27082702170a174a071725121707251743180317421))).map Grid.toRows)
private def box6980_9_gram21_run16 : Option (Grid 12) := box6980_9_gram21_run16Rows.map Grid.ofRows
private theorem box6980_9_gram21_run16_eq : (box6980_9_gram21_run8.bind (run row6980Orientation.signs 8 0x72513251652121703210b286b376826576539143b562a57172516521a27082702170a174a071725121707251743180317421)) = box6980_9_gram21_run16 := by decide +kernel

private def box6980_9_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram21_run16.bind (run row6980Orientation.signs 8 0x72513251652121703210b286b376826576539143b562a57172516521a27082702170))).map Grid.toRows)
private def box6980_9_gram21_run24 : Option (Grid 12) := box6980_9_gram21_run24Rows.map Grid.ofRows
private theorem box6980_9_gram21_run24_eq : (box6980_9_gram21_run16.bind (run row6980Orientation.signs 8 0x72513251652121703210b286b376826576539143b562a57172516521a27082702170)) = box6980_9_gram21_run24 := by decide +kernel

private def box6980_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram21_run24.bind (run row6980Orientation.signs 8 0x72513251652121703210b286b37682657653))).map Grid.toRows)
private def box6980_9_gram21_run32 : Option (Grid 12) := box6980_9_gram21_run32Rows.map Grid.ofRows
private theorem box6980_9_gram21_run32_eq : (box6980_9_gram21_run24.bind (run row6980Orientation.signs 8 0x72513251652121703210b286b37682657653)) = box6980_9_gram21_run32 := by decide +kernel

private def box6980_9_gram21_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram21_run32.bind (run row6980Orientation.signs 1 0x7251))).map Grid.toRows)
private def box6980_9_gram21_run40 : Option (Grid 12) := box6980_9_gram21_run40Rows.map Grid.ofRows
private theorem box6980_9_gram21_run40_eq : (box6980_9_gram21_run32.bind (run row6980Orientation.signs 1 0x7251)) = box6980_9_gram21_run40 := by decide +kernel

private theorem box6980_9_gram21_run : box6980_9_gram19_right.bind (run row6980Orientation.signs 41 0x72513251652121703210b286b376826576539143b562a57172516521a27082702170a174a07172512170725174318031742121704230b58671836083867370638753765381537153615360523251a0515031) = box6980_9_gram21_run40 :=
  run_from_eq row6980Orientation.signs 8 33 0x72513251652121703210b286b376826576539143b562a57172516521a27082702170a174a07172512170725174318031742121704230b58671836083867370638753765381537153615360523251a0515031 box6980_9_gram21_run0_eq (run_from_eq row6980Orientation.signs 8 25 0x72513251652121703210b286b376826576539143b562a57172516521a27082702170a174a07172512170725174318031742121704230b58671836083867370638753 box6980_9_gram21_run8_eq (run_from_eq row6980Orientation.signs 8 17 0x72513251652121703210b286b376826576539143b562a57172516521a27082702170a174a071725121707251743180317421 box6980_9_gram21_run16_eq (run_from_eq row6980Orientation.signs 8 9 0x72513251652121703210b286b376826576539143b562a57172516521a27082702170 box6980_9_gram21_run24_eq (run_from_eq row6980Orientation.signs 8 1 0x72513251652121703210b286b37682657653 box6980_9_gram21_run32_eq (box6980_9_gram21_run40_eq)))))

private def box6980_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram21_run40 0 0 3 4 (34601359725316) false).map Grid.toRows)
private def box6980_9_gram21_left : Option (Grid 12) := box6980_9_gram21_leftRows.map Grid.ofRows
private theorem box6980_9_gram21_left_eq : splitChild? row6980Orientation.signs box6980_9_gram21_run40 0 0 3 4 (34601359725316) false = box6980_9_gram21_left := by decide +kernel

private def box6980_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram21_run40 0 0 3 4 (34601359725316) true).map Grid.toRows)
private def box6980_9_gram21_right : Option (Grid 12) := box6980_9_gram21_rightRows.map Grid.ofRows
private theorem box6980_9_gram21_right_eq : splitChild? row6980Orientation.signs box6980_9_gram21_run40 0 0 3 4 (34601359725316) true = box6980_9_gram21_right := by decide +kernel

private def box6980_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram21_left.bind (run row6980Orientation.signs 8 0x504254714261645174a064baa086b476b465547354636453b4325471a071a65174a0a87064ba42a7a2b6a086b376a174a071a651b72174a0a870a086b1a4a174b143a172b43274a0a87042a7a2b6a086a651a870a873a372a571a271a071a2514230a1747483843174314031))).map Grid.toRows)
private def box6980_9_gram22_run0 : Option (Grid 12) := box6980_9_gram22_run0Rows.map Grid.ofRows
private theorem box6980_9_gram22_run0_eq : (box6980_9_gram21_left.bind (run row6980Orientation.signs 8 0x504254714261645174a064baa086b476b465547354636453b4325471a071a65174a0a87064ba42a7a2b6a086b376a174a071a651b72174a0a870a086b1a4a174b143a172b43274a0a87042a7a2b6a086a651a870a873a372a571a271a071a2514230a1747483843174314031)) = box6980_9_gram22_run0 := by decide +kernel

private def box6980_9_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram22_run0.bind (run row6980Orientation.signs 8 0x504254714261645174a064baa086b476b465547354636453b4325471a071a65174a0a87064ba42a7a2b6a086b376a174a071a651b72174a0a870a086b1a4a174b143a172b43274a0a87042a7a2b6a086a651a870a873a372a571a271))).map Grid.toRows)
private def box6980_9_gram22_run8 : Option (Grid 12) := box6980_9_gram22_run8Rows.map Grid.ofRows
private theorem box6980_9_gram22_run8_eq : (box6980_9_gram22_run0.bind (run row6980Orientation.signs 8 0x504254714261645174a064baa086b476b465547354636453b4325471a071a65174a0a87064ba42a7a2b6a086b376a174a071a651b72174a0a870a086b1a4a174b143a172b43274a0a87042a7a2b6a086a651a870a873a372a571a271)) = box6980_9_gram22_run8 := by decide +kernel

private def box6980_9_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram22_run8.bind (run row6980Orientation.signs 8 0x504254714261645174a064baa086b476b465547354636453b4325471a071a65174a0a87064ba42a7a2b6a086b376a174a071a651b72174a0a870a086b1a4a174b143a172b43274a0a87042a7))).map Grid.toRows)
private def box6980_9_gram22_run16 : Option (Grid 12) := box6980_9_gram22_run16Rows.map Grid.ofRows
private theorem box6980_9_gram22_run16_eq : (box6980_9_gram22_run8.bind (run row6980Orientation.signs 8 0x504254714261645174a064baa086b476b465547354636453b4325471a071a65174a0a87064ba42a7a2b6a086b376a174a071a651b72174a0a870a086b1a4a174b143a172b43274a0a87042a7)) = box6980_9_gram22_run16 := by decide +kernel

private def box6980_9_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram22_run16.bind (run row6980Orientation.signs 8 0x504254714261645174a064baa086b476b465547354636453b4325471a071a65174a0a87064ba42a7a2b6a086b376a174a071a651b72174a0a870a086))).map Grid.toRows)
private def box6980_9_gram22_run24 : Option (Grid 12) := box6980_9_gram22_run24Rows.map Grid.ofRows
private theorem box6980_9_gram22_run24_eq : (box6980_9_gram22_run16.bind (run row6980Orientation.signs 8 0x504254714261645174a064baa086b476b465547354636453b4325471a071a65174a0a87064ba42a7a2b6a086b376a174a071a651b72174a0a870a086)) = box6980_9_gram22_run24 := by decide +kernel

private def box6980_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram22_run24.bind (run row6980Orientation.signs 8 0x504254714261645174a064baa086b476b465547354636453b4325471a071a65174a0a87064ba42a7a2b6a086))).map Grid.toRows)
private def box6980_9_gram22_run32 : Option (Grid 12) := box6980_9_gram22_run32Rows.map Grid.ofRows
private theorem box6980_9_gram22_run32_eq : (box6980_9_gram22_run24.bind (run row6980Orientation.signs 8 0x504254714261645174a064baa086b476b465547354636453b4325471a071a65174a0a87064ba42a7a2b6a086)) = box6980_9_gram22_run32 := by decide +kernel

private def box6980_9_gram22_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram22_run32.bind (run row6980Orientation.signs 8 0x504254714261645174a064baa086b476b465547354636453b4325471))).map Grid.toRows)
private def box6980_9_gram22_run40 : Option (Grid 12) := box6980_9_gram22_run40Rows.map Grid.ofRows
private theorem box6980_9_gram22_run40_eq : (box6980_9_gram22_run32.bind (run row6980Orientation.signs 8 0x504254714261645174a064baa086b476b465547354636453b4325471)) = box6980_9_gram22_run40 := by decide +kernel

private def box6980_9_gram22_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram22_run40.bind (run row6980Orientation.signs 6 0x504254714261645174a064ba))).map Grid.toRows)
private def box6980_9_gram22_run48 : Option (Grid 12) := box6980_9_gram22_run48Rows.map Grid.ofRows
private theorem box6980_9_gram22_run48_eq : (box6980_9_gram22_run40.bind (run row6980Orientation.signs 6 0x504254714261645174a064ba)) = box6980_9_gram22_run48 := by decide +kernel

private theorem box6980_9_gram22_run : box6980_9_gram21_left.bind (run row6980Orientation.signs 54 0x504254714261645174a064baa086b476b465547354636453b4325471a071a65174a0a87064ba42a7a2b6a086b376a174a071a651b72174a0a870a086b1a4a174b143a172b43274a0a87042a7a2b6a086a651a870a873a372a571a271a071a2514230a1747483843174314031) = box6980_9_gram22_run48 :=
  run_from_eq row6980Orientation.signs 8 46 0x504254714261645174a064baa086b476b465547354636453b4325471a071a65174a0a87064ba42a7a2b6a086b376a174a071a651b72174a0a870a086b1a4a174b143a172b43274a0a87042a7a2b6a086a651a870a873a372a571a271a071a2514230a1747483843174314031 box6980_9_gram22_run0_eq (run_from_eq row6980Orientation.signs 8 38 0x504254714261645174a064baa086b476b465547354636453b4325471a071a65174a0a87064ba42a7a2b6a086b376a174a071a651b72174a0a870a086b1a4a174b143a172b43274a0a87042a7a2b6a086a651a870a873a372a571a271 box6980_9_gram22_run8_eq (run_from_eq row6980Orientation.signs 8 30 0x504254714261645174a064baa086b476b465547354636453b4325471a071a65174a0a87064ba42a7a2b6a086b376a174a071a651b72174a0a870a086b1a4a174b143a172b43274a0a87042a7 box6980_9_gram22_run16_eq (run_from_eq row6980Orientation.signs 8 22 0x504254714261645174a064baa086b476b465547354636453b4325471a071a65174a0a87064ba42a7a2b6a086b376a174a071a651b72174a0a870a086 box6980_9_gram22_run24_eq (run_from_eq row6980Orientation.signs 8 14 0x504254714261645174a064baa086b476b465547354636453b4325471a071a65174a0a87064ba42a7a2b6a086 box6980_9_gram22_run32_eq (run_from_eq row6980Orientation.signs 8 6 0x504254714261645174a064baa086b476b465547354636453b4325471 box6980_9_gram22_run40_eq (box6980_9_gram22_run48_eq))))))

def box6980_9_gram22 : Tree 12 := .close 54 0x504254714261645174a064baa086b476b465547354636453b4325471a071a65174a0a87064ba42a7a2b6a086b376a174a071a651b72174a0a870a086b1a4a174b143a172b43274a0a87042a7a2b6a086a651a870a873a372a571a271a071a2514230a1747483843174314031
private theorem box6980_9_gram22_checked : box6980_9_gram22.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box6980_9_gram22_run (by decide +kernel)

private def box6980_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram21_right.bind (run row6980Orientation.signs 8 0x90838053904350439072405293425042543232404230429893859285954184315431403154214230))).map Grid.toRows)
private def box6980_9_gram23_run0 : Option (Grid 12) := box6980_9_gram23_run0Rows.map Grid.ofRows
private theorem box6980_9_gram23_run0_eq : (box6980_9_gram21_right.bind (run row6980Orientation.signs 8 0x90838053904350439072405293425042543232404230429893859285954184315431403154214230)) = box6980_9_gram23_run0 := by decide +kernel

private def box6980_9_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram23_run0.bind (run row6980Orientation.signs 8 0x908380539043504390724052934250425432324042304298))).map Grid.toRows)
private def box6980_9_gram23_run8 : Option (Grid 12) := box6980_9_gram23_run8Rows.map Grid.ofRows
private theorem box6980_9_gram23_run8_eq : (box6980_9_gram23_run0.bind (run row6980Orientation.signs 8 0x908380539043504390724052934250425432324042304298)) = box6980_9_gram23_run8 := by decide +kernel

private def box6980_9_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram23_run8.bind (run row6980Orientation.signs 4 0x9083805390435043))).map Grid.toRows)
private def box6980_9_gram23_run16 : Option (Grid 12) := box6980_9_gram23_run16Rows.map Grid.ofRows
private theorem box6980_9_gram23_run16_eq : (box6980_9_gram23_run8.bind (run row6980Orientation.signs 4 0x9083805390435043)) = box6980_9_gram23_run16 := by decide +kernel

private theorem box6980_9_gram23_run : box6980_9_gram21_right.bind (run row6980Orientation.signs 20 0x90838053904350439072405293425042543232404230429893859285954184315431403154214230) = box6980_9_gram23_run16 :=
  run_from_eq row6980Orientation.signs 8 12 0x90838053904350439072405293425042543232404230429893859285954184315431403154214230 box6980_9_gram23_run0_eq (run_from_eq row6980Orientation.signs 8 4 0x908380539043504390724052934250425432324042304298 box6980_9_gram23_run8_eq (box6980_9_gram23_run16_eq))

def box6980_9_gram23 : Tree 12 := .close 20 0x90838053904350439072405293425042543232404230429893859285954184315431403154214230
private theorem box6980_9_gram23_checked : box6980_9_gram23.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box6980_9_gram23_run (by decide +kernel)

def box6980_9_gram21 : Tree 12 := .split 41 0x72513251652121703210b286b376826576539143b562a57172516521a27082702170a174a07172512170725174318031742121704230b58671836083867370638753765381537153615360523251a0515031 3 4 (34601359725316) box6980_9_gram22 box6980_9_gram23
private theorem box6980_9_gram21_checked : box6980_9_gram21.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram19_right = true :=
  Tree.checkToFrom_split_eq box6980_9_gram21_run box6980_9_gram21_left_eq box6980_9_gram21_right_eq box6980_9_gram22_checked box6980_9_gram23_checked

def box6980_9_gram19 : Tree 12 := .split 0 0x0 3 5 (-90393143993211) box6980_9_gram20 box6980_9_gram21
private theorem box6980_9_gram19_checked : box6980_9_gram19.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box6980_9_gram19_run box6980_9_gram19_left_eq box6980_9_gram19_right_eq box6980_9_gram20_checked box6980_9_gram21_checked

private def box6980_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram18_right.bind (run row6980Orientation.signs 2 0x72512170))).map Grid.toRows)
private def box6980_9_gram24_run0 : Option (Grid 12) := box6980_9_gram24_run0Rows.map Grid.ofRows
private theorem box6980_9_gram24_run0_eq : (box6980_9_gram18_right.bind (run row6980Orientation.signs 2 0x72512170)) = box6980_9_gram24_run0 := by decide +kernel

private theorem box6980_9_gram24_run : box6980_9_gram18_right.bind (run row6980Orientation.signs 2 0x72512170) = box6980_9_gram24_run0 :=
  box6980_9_gram24_run0_eq

private def box6980_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram24_run0 0 0 3 5 (-90393143993211) false).map Grid.toRows)
private def box6980_9_gram24_left : Option (Grid 12) := box6980_9_gram24_leftRows.map Grid.ofRows
private theorem box6980_9_gram24_left_eq : splitChild? row6980Orientation.signs box6980_9_gram24_run0 0 0 3 5 (-90393143993211) false = box6980_9_gram24_left := by decide +kernel

private def box6980_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram24_run0 0 0 3 5 (-90393143993211) true).map Grid.toRows)
private def box6980_9_gram24_right : Option (Grid 12) := box6980_9_gram24_rightRows.map Grid.ofRows
private theorem box6980_9_gram24_right_eq : splitChild? row6980Orientation.signs box6980_9_gram24_run0 0 0 3 5 (-90393143993211) true = box6980_9_gram24_right := by decide +kernel

private def box6980_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram24_left.bind (run row6980Orientation.signs 8 0xb261b251b1a4a17474a2a172b432b5a1b351725132512170423042a7a2b6b286a176b165b562b5a1a571a2713261a651765172516521a27082702170a176b165b1a4a1747483867371637063b562b152a571a071a651765172518431743165212170b586a174718370638753765381536153))).map Grid.toRows)
private def box6980_9_gram25_run0 : Option (Grid 12) := box6980_9_gram25_run0Rows.map Grid.ofRows
private theorem box6980_9_gram25_run0_eq : (box6980_9_gram24_left.bind (run row6980Orientation.signs 8 0xb261b251b1a4a17474a2a172b432b5a1b351725132512170423042a7a2b6b286a176b165b562b5a1a571a2713261a651765172516521a27082702170a176b165b1a4a1747483867371637063b562b152a571a071a651765172518431743165212170b586a174718370638753765381536153)) = box6980_9_gram25_run0 := by decide +kernel

private def box6980_9_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram25_run0.bind (run row6980Orientation.signs 8 0xb261b251b1a4a17474a2a172b432b5a1b351725132512170423042a7a2b6b286a176b165b562b5a1a571a2713261a651765172516521a27082702170a176b165b1a4a1747483867371637063b562b152a571a071a651765172518431743165212170))).map Grid.toRows)
private def box6980_9_gram25_run8 : Option (Grid 12) := box6980_9_gram25_run8Rows.map Grid.ofRows
private theorem box6980_9_gram25_run8_eq : (box6980_9_gram25_run0.bind (run row6980Orientation.signs 8 0xb261b251b1a4a17474a2a172b432b5a1b351725132512170423042a7a2b6b286a176b165b562b5a1a571a2713261a651765172516521a27082702170a176b165b1a4a1747483867371637063b562b152a571a071a651765172518431743165212170)) = box6980_9_gram25_run8 := by decide +kernel

private def box6980_9_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram25_run8.bind (run row6980Orientation.signs 8 0xb261b251b1a4a17474a2a172b432b5a1b351725132512170423042a7a2b6b286a176b165b562b5a1a571a2713261a651765172516521a27082702170a176b165b1a4a1747483867371637063b562b152a571))).map Grid.toRows)
private def box6980_9_gram25_run16 : Option (Grid 12) := box6980_9_gram25_run16Rows.map Grid.ofRows
private theorem box6980_9_gram25_run16_eq : (box6980_9_gram25_run8.bind (run row6980Orientation.signs 8 0xb261b251b1a4a17474a2a172b432b5a1b351725132512170423042a7a2b6b286a176b165b562b5a1a571a2713261a651765172516521a27082702170a176b165b1a4a1747483867371637063b562b152a571)) = box6980_9_gram25_run16 := by decide +kernel

private def box6980_9_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram25_run16.bind (run row6980Orientation.signs 8 0xb261b251b1a4a17474a2a172b432b5a1b351725132512170423042a7a2b6b286a176b165b562b5a1a571a2713261a651765172516521a27082702170a176b165b1a4))).map Grid.toRows)
private def box6980_9_gram25_run24 : Option (Grid 12) := box6980_9_gram25_run24Rows.map Grid.ofRows
private theorem box6980_9_gram25_run24_eq : (box6980_9_gram25_run16.bind (run row6980Orientation.signs 8 0xb261b251b1a4a17474a2a172b432b5a1b351725132512170423042a7a2b6b286a176b165b562b5a1a571a2713261a651765172516521a27082702170a176b165b1a4)) = box6980_9_gram25_run24 := by decide +kernel

private def box6980_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram25_run24.bind (run row6980Orientation.signs 8 0xb261b251b1a4a17474a2a172b432b5a1b351725132512170423042a7a2b6b286a176b165b562b5a1a571a2713261a6517651))).map Grid.toRows)
private def box6980_9_gram25_run32 : Option (Grid 12) := box6980_9_gram25_run32Rows.map Grid.ofRows
private theorem box6980_9_gram25_run32_eq : (box6980_9_gram25_run24.bind (run row6980Orientation.signs 8 0xb261b251b1a4a17474a2a172b432b5a1b351725132512170423042a7a2b6b286a176b165b562b5a1a571a2713261a6517651)) = box6980_9_gram25_run32 := by decide +kernel

private def box6980_9_gram25_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram25_run32.bind (run row6980Orientation.signs 8 0xb261b251b1a4a17474a2a172b432b5a1b351725132512170423042a7a2b6b286a176))).map Grid.toRows)
private def box6980_9_gram25_run40 : Option (Grid 12) := box6980_9_gram25_run40Rows.map Grid.ofRows
private theorem box6980_9_gram25_run40_eq : (box6980_9_gram25_run32.bind (run row6980Orientation.signs 8 0xb261b251b1a4a17474a2a172b432b5a1b351725132512170423042a7a2b6b286a176)) = box6980_9_gram25_run40 := by decide +kernel

private def box6980_9_gram25_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram25_run40.bind (run row6980Orientation.signs 8 0xb261b251b1a4a17474a2a172b432b5a1b351))).map Grid.toRows)
private def box6980_9_gram25_run48 : Option (Grid 12) := box6980_9_gram25_run48Rows.map Grid.ofRows
private theorem box6980_9_gram25_run48_eq : (box6980_9_gram25_run40.bind (run row6980Orientation.signs 8 0xb261b251b1a4a17474a2a172b432b5a1b351)) = box6980_9_gram25_run48 := by decide +kernel

private def box6980_9_gram25_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram25_run48.bind (run row6980Orientation.signs 1 0xb261))).map Grid.toRows)
private def box6980_9_gram25_run56 : Option (Grid 12) := box6980_9_gram25_run56Rows.map Grid.ofRows
private theorem box6980_9_gram25_run56_eq : (box6980_9_gram25_run48.bind (run row6980Orientation.signs 1 0xb261)) = box6980_9_gram25_run56 := by decide +kernel

private theorem box6980_9_gram25_run : box6980_9_gram24_left.bind (run row6980Orientation.signs 57 0xb261b251b1a4a17474a2a172b432b5a1b351725132512170423042a7a2b6b286a176b165b562b5a1a571a2713261a651765172516521a27082702170a176b165b1a4a1747483867371637063b562b152a571a071a651765172518431743165212170b586a174718370638753765381536153) = box6980_9_gram25_run56 :=
  run_from_eq row6980Orientation.signs 8 49 0xb261b251b1a4a17474a2a172b432b5a1b351725132512170423042a7a2b6b286a176b165b562b5a1a571a2713261a651765172516521a27082702170a176b165b1a4a1747483867371637063b562b152a571a071a651765172518431743165212170b586a174718370638753765381536153 box6980_9_gram25_run0_eq (run_from_eq row6980Orientation.signs 8 41 0xb261b251b1a4a17474a2a172b432b5a1b351725132512170423042a7a2b6b286a176b165b562b5a1a571a2713261a651765172516521a27082702170a176b165b1a4a1747483867371637063b562b152a571a071a651765172518431743165212170 box6980_9_gram25_run8_eq (run_from_eq row6980Orientation.signs 8 33 0xb261b251b1a4a17474a2a172b432b5a1b351725132512170423042a7a2b6b286a176b165b562b5a1a571a2713261a651765172516521a27082702170a176b165b1a4a1747483867371637063b562b152a571 box6980_9_gram25_run16_eq (run_from_eq row6980Orientation.signs 8 25 0xb261b251b1a4a17474a2a172b432b5a1b351725132512170423042a7a2b6b286a176b165b562b5a1a571a2713261a651765172516521a27082702170a176b165b1a4 box6980_9_gram25_run24_eq (run_from_eq row6980Orientation.signs 8 17 0xb261b251b1a4a17474a2a172b432b5a1b351725132512170423042a7a2b6b286a176b165b562b5a1a571a2713261a6517651 box6980_9_gram25_run32_eq (run_from_eq row6980Orientation.signs 8 9 0xb261b251b1a4a17474a2a172b432b5a1b351725132512170423042a7a2b6b286a176 box6980_9_gram25_run40_eq (run_from_eq row6980Orientation.signs 8 1 0xb261b251b1a4a17474a2a172b432b5a1b351 box6980_9_gram25_run48_eq (box6980_9_gram25_run56_eq)))))))

def box6980_9_gram25 : Tree 12 := .close 57 0xb261b251b1a4a17474a2a172b432b5a1b351725132512170423042a7a2b6b286a176b165b562b5a1a571a2713261a651765172516521a27082702170a176b165b1a4a1747483867371637063b562b152a571a071a651765172518431743165212170b586a174718370638753765381536153
private theorem box6980_9_gram25_checked : box6980_9_gram25.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box6980_9_gram25_run (by decide +kernel)

private def box6980_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram24_right.bind (run row6980Orientation.signs 8 0x92719780978590719780958696819381b286b3768265b1659143b562938172513251605190416521217076539143b152a571725180316521827021705410b586a1747183867370638753765381537153615360525031))).map Grid.toRows)
private def box6980_9_gram26_run0 : Option (Grid 12) := box6980_9_gram26_run0Rows.map Grid.ofRows
private theorem box6980_9_gram26_run0_eq : (box6980_9_gram24_right.bind (run row6980Orientation.signs 8 0x92719780978590719780958696819381b286b3768265b1659143b562938172513251605190416521217076539143b152a571725180316521827021705410b586a1747183867370638753765381537153615360525031)) = box6980_9_gram26_run0 := by decide +kernel

private def box6980_9_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram26_run0.bind (run row6980Orientation.signs 8 0x92719780978590719780958696819381b286b3768265b1659143b562938172513251605190416521217076539143b152a571725180316521827021705410b586a17471838673))).map Grid.toRows)
private def box6980_9_gram26_run8 : Option (Grid 12) := box6980_9_gram26_run8Rows.map Grid.ofRows
private theorem box6980_9_gram26_run8_eq : (box6980_9_gram26_run0.bind (run row6980Orientation.signs 8 0x92719780978590719780958696819381b286b3768265b1659143b562938172513251605190416521217076539143b152a571725180316521827021705410b586a17471838673)) = box6980_9_gram26_run8 := by decide +kernel

private def box6980_9_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram26_run8.bind (run row6980Orientation.signs 8 0x92719780978590719780958696819381b286b3768265b1659143b562938172513251605190416521217076539143b152a57172518031))).map Grid.toRows)
private def box6980_9_gram26_run16 : Option (Grid 12) := box6980_9_gram26_run16Rows.map Grid.ofRows
private theorem box6980_9_gram26_run16_eq : (box6980_9_gram26_run8.bind (run row6980Orientation.signs 8 0x92719780978590719780958696819381b286b3768265b1659143b562938172513251605190416521217076539143b152a57172518031)) = box6980_9_gram26_run16 := by decide +kernel

private def box6980_9_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram26_run16.bind (run row6980Orientation.signs 8 0x92719780978590719780958696819381b286b3768265b1659143b56293817251325160519041))).map Grid.toRows)
private def box6980_9_gram26_run24 : Option (Grid 12) := box6980_9_gram26_run24Rows.map Grid.ofRows
private theorem box6980_9_gram26_run24_eq : (box6980_9_gram26_run16.bind (run row6980Orientation.signs 8 0x92719780978590719780958696819381b286b3768265b1659143b56293817251325160519041)) = box6980_9_gram26_run24 := by decide +kernel

private def box6980_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram26_run24.bind (run row6980Orientation.signs 8 0x92719780978590719780958696819381b286b3768265))).map Grid.toRows)
private def box6980_9_gram26_run32 : Option (Grid 12) := box6980_9_gram26_run32Rows.map Grid.ofRows
private theorem box6980_9_gram26_run32_eq : (box6980_9_gram26_run24.bind (run row6980Orientation.signs 8 0x92719780978590719780958696819381b286b3768265)) = box6980_9_gram26_run32 := by decide +kernel

private def box6980_9_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram26_run32.bind (run row6980Orientation.signs 3 0x927197809785))).map Grid.toRows)
private def box6980_9_gram26_run40 : Option (Grid 12) := box6980_9_gram26_run40Rows.map Grid.ofRows
private theorem box6980_9_gram26_run40_eq : (box6980_9_gram26_run32.bind (run row6980Orientation.signs 3 0x927197809785)) = box6980_9_gram26_run40 := by decide +kernel

private theorem box6980_9_gram26_run : box6980_9_gram24_right.bind (run row6980Orientation.signs 43 0x92719780978590719780958696819381b286b3768265b1659143b562938172513251605190416521217076539143b152a571725180316521827021705410b586a1747183867370638753765381537153615360525031) = box6980_9_gram26_run40 :=
  run_from_eq row6980Orientation.signs 8 35 0x92719780978590719780958696819381b286b3768265b1659143b562938172513251605190416521217076539143b152a571725180316521827021705410b586a1747183867370638753765381537153615360525031 box6980_9_gram26_run0_eq (run_from_eq row6980Orientation.signs 8 27 0x92719780978590719780958696819381b286b3768265b1659143b562938172513251605190416521217076539143b152a571725180316521827021705410b586a17471838673 box6980_9_gram26_run8_eq (run_from_eq row6980Orientation.signs 8 19 0x92719780978590719780958696819381b286b3768265b1659143b562938172513251605190416521217076539143b152a57172518031 box6980_9_gram26_run16_eq (run_from_eq row6980Orientation.signs 8 11 0x92719780978590719780958696819381b286b3768265b1659143b56293817251325160519041 box6980_9_gram26_run24_eq (run_from_eq row6980Orientation.signs 8 3 0x92719780978590719780958696819381b286b3768265 box6980_9_gram26_run32_eq (box6980_9_gram26_run40_eq)))))

private def box6980_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram26_run40 0 0 3 4 (34601359725316) false).map Grid.toRows)
private def box6980_9_gram26_left : Option (Grid 12) := box6980_9_gram26_leftRows.map Grid.ofRows
private theorem box6980_9_gram26_left_eq : splitChild? row6980Orientation.signs box6980_9_gram26_run40 0 0 3 4 (34601359725316) false = box6980_9_gram26_left := by decide +kernel

private def box6980_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram26_run40 0 0 3 4 (34601359725316) true).map Grid.toRows)
private def box6980_9_gram26_right : Option (Grid 12) := box6980_9_gram26_rightRows.map Grid.ofRows
private theorem box6980_9_gram26_right_eq : splitChild? row6980Orientation.signs box6980_9_gram26_run40 0 0 3 4 (34601359725316) true = box6980_9_gram26_right := by decide +kernel

private def box6980_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram26_left.bind (run row6980Orientation.signs 8 0x70a47463406364baa086b465b451a87064baa086b1a4a172b432a87042a7a2b6a873a372a072a271a651a270a2b6a376a571a071b461a651542164304230a17474838431743154314031))).map Grid.toRows)
private def box6980_9_gram27_run0 : Option (Grid 12) := box6980_9_gram27_run0Rows.map Grid.ofRows
private theorem box6980_9_gram27_run0_eq : (box6980_9_gram26_left.bind (run row6980Orientation.signs 8 0x70a47463406364baa086b465b451a87064baa086b1a4a172b432a87042a7a2b6a873a372a072a271a651a270a2b6a376a571a071b461a651542164304230a17474838431743154314031)) = box6980_9_gram27_run0 := by decide +kernel

private def box6980_9_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram27_run0.bind (run row6980Orientation.signs 8 0x70a47463406364baa086b465b451a87064baa086b1a4a172b432a87042a7a2b6a873a372a072a271a651a270a2b6a376a571a071b461a6515421))).map Grid.toRows)
private def box6980_9_gram27_run8 : Option (Grid 12) := box6980_9_gram27_run8Rows.map Grid.ofRows
private theorem box6980_9_gram27_run8_eq : (box6980_9_gram27_run0.bind (run row6980Orientation.signs 8 0x70a47463406364baa086b465b451a87064baa086b1a4a172b432a87042a7a2b6a873a372a072a271a651a270a2b6a376a571a071b461a6515421)) = box6980_9_gram27_run8 := by decide +kernel

private def box6980_9_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram27_run8.bind (run row6980Orientation.signs 8 0x70a47463406364baa086b465b451a87064baa086b1a4a172b432a87042a7a2b6a873a372a072a271a651))).map Grid.toRows)
private def box6980_9_gram27_run16 : Option (Grid 12) := box6980_9_gram27_run16Rows.map Grid.ofRows
private theorem box6980_9_gram27_run16_eq : (box6980_9_gram27_run8.bind (run row6980Orientation.signs 8 0x70a47463406364baa086b465b451a87064baa086b1a4a172b432a87042a7a2b6a873a372a072a271a651)) = box6980_9_gram27_run16 := by decide +kernel

private def box6980_9_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram27_run16.bind (run row6980Orientation.signs 8 0x70a47463406364baa086b465b451a87064baa086b1a4a172b432))).map Grid.toRows)
private def box6980_9_gram27_run24 : Option (Grid 12) := box6980_9_gram27_run24Rows.map Grid.ofRows
private theorem box6980_9_gram27_run24_eq : (box6980_9_gram27_run16.bind (run row6980Orientation.signs 8 0x70a47463406364baa086b465b451a87064baa086b1a4a172b432)) = box6980_9_gram27_run24 := by decide +kernel

private def box6980_9_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram27_run24.bind (run row6980Orientation.signs 5 0x70a47463406364baa086))).map Grid.toRows)
private def box6980_9_gram27_run32 : Option (Grid 12) := box6980_9_gram27_run32Rows.map Grid.ofRows
private theorem box6980_9_gram27_run32_eq : (box6980_9_gram27_run24.bind (run row6980Orientation.signs 5 0x70a47463406364baa086)) = box6980_9_gram27_run32 := by decide +kernel

private theorem box6980_9_gram27_run : box6980_9_gram26_left.bind (run row6980Orientation.signs 37 0x70a47463406364baa086b465b451a87064baa086b1a4a172b432a87042a7a2b6a873a372a072a271a651a270a2b6a376a571a071b461a651542164304230a17474838431743154314031) = box6980_9_gram27_run32 :=
  run_from_eq row6980Orientation.signs 8 29 0x70a47463406364baa086b465b451a87064baa086b1a4a172b432a87042a7a2b6a873a372a072a271a651a270a2b6a376a571a071b461a651542164304230a17474838431743154314031 box6980_9_gram27_run0_eq (run_from_eq row6980Orientation.signs 8 21 0x70a47463406364baa086b465b451a87064baa086b1a4a172b432a87042a7a2b6a873a372a072a271a651a270a2b6a376a571a071b461a6515421 box6980_9_gram27_run8_eq (run_from_eq row6980Orientation.signs 8 13 0x70a47463406364baa086b465b451a87064baa086b1a4a172b432a87042a7a2b6a873a372a072a271a651 box6980_9_gram27_run16_eq (run_from_eq row6980Orientation.signs 8 5 0x70a47463406364baa086b465b451a87064baa086b1a4a172b432 box6980_9_gram27_run24_eq (box6980_9_gram27_run32_eq))))

def box6980_9_gram27 : Tree 12 := .close 37 0x70a47463406364baa086b465b451a87064baa086b1a4a172b432a87042a7a2b6a873a372a072a271a651a270a2b6a376a571a071b461a651542164304230a17474838431743154314031
private theorem box6980_9_gram27_checked : box6980_9_gram27.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box6980_9_gram27_run (by decide +kernel)

private def box6980_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram26_right.bind (run row6980Orientation.signs 8 0x51b6b586b894b194914391729742b45174519241543154219780423042989785b1a493849084a174748395439243904354328431423140314230))).map Grid.toRows)
private def box6980_9_gram28_run0 : Option (Grid 12) := box6980_9_gram28_run0Rows.map Grid.ofRows
private theorem box6980_9_gram28_run0_eq : (box6980_9_gram26_right.bind (run row6980Orientation.signs 8 0x51b6b586b894b194914391729742b45174519241543154219780423042989785b1a493849084a174748395439243904354328431423140314230)) = box6980_9_gram28_run0 := by decide +kernel

private def box6980_9_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram28_run0.bind (run row6980Orientation.signs 8 0x51b6b586b894b194914391729742b45174519241543154219780423042989785b1a493849084a1747483))).map Grid.toRows)
private def box6980_9_gram28_run8 : Option (Grid 12) := box6980_9_gram28_run8Rows.map Grid.ofRows
private theorem box6980_9_gram28_run8_eq : (box6980_9_gram28_run0.bind (run row6980Orientation.signs 8 0x51b6b586b894b194914391729742b45174519241543154219780423042989785b1a493849084a1747483)) = box6980_9_gram28_run8 := by decide +kernel

private def box6980_9_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram28_run8.bind (run row6980Orientation.signs 8 0x51b6b586b894b194914391729742b45174519241543154219780))).map Grid.toRows)
private def box6980_9_gram28_run16 : Option (Grid 12) := box6980_9_gram28_run16Rows.map Grid.ofRows
private theorem box6980_9_gram28_run16_eq : (box6980_9_gram28_run8.bind (run row6980Orientation.signs 8 0x51b6b586b894b194914391729742b45174519241543154219780)) = box6980_9_gram28_run16 := by decide +kernel

private def box6980_9_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram28_run16.bind (run row6980Orientation.signs 5 0x51b6b586b894b1949143))).map Grid.toRows)
private def box6980_9_gram28_run24 : Option (Grid 12) := box6980_9_gram28_run24Rows.map Grid.ofRows
private theorem box6980_9_gram28_run24_eq : (box6980_9_gram28_run16.bind (run row6980Orientation.signs 5 0x51b6b586b894b1949143)) = box6980_9_gram28_run24 := by decide +kernel

private theorem box6980_9_gram28_run : box6980_9_gram26_right.bind (run row6980Orientation.signs 29 0x51b6b586b894b194914391729742b45174519241543154219780423042989785b1a493849084a174748395439243904354328431423140314230) = box6980_9_gram28_run24 :=
  run_from_eq row6980Orientation.signs 8 21 0x51b6b586b894b194914391729742b45174519241543154219780423042989785b1a493849084a174748395439243904354328431423140314230 box6980_9_gram28_run0_eq (run_from_eq row6980Orientation.signs 8 13 0x51b6b586b894b194914391729742b45174519241543154219780423042989785b1a493849084a1747483 box6980_9_gram28_run8_eq (run_from_eq row6980Orientation.signs 8 5 0x51b6b586b894b194914391729742b45174519241543154219780 box6980_9_gram28_run16_eq (box6980_9_gram28_run24_eq)))

def box6980_9_gram28 : Tree 12 := .close 29 0x51b6b586b894b194914391729742b45174519241543154219780423042989785b1a493849084a174748395439243904354328431423140314230
private theorem box6980_9_gram28_checked : box6980_9_gram28.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box6980_9_gram28_run (by decide +kernel)

def box6980_9_gram26 : Tree 12 := .split 43 0x92719780978590719780958696819381b286b3768265b1659143b562938172513251605190416521217076539143b152a571725180316521827021705410b586a1747183867370638753765381537153615360525031 3 4 (34601359725316) box6980_9_gram27 box6980_9_gram28
private theorem box6980_9_gram26_checked : box6980_9_gram26.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box6980_9_gram26_run box6980_9_gram26_left_eq box6980_9_gram26_right_eq box6980_9_gram27_checked box6980_9_gram28_checked

def box6980_9_gram24 : Tree 12 := .split 2 0x72512170 3 5 (-90393143993211) box6980_9_gram25 box6980_9_gram26
private theorem box6980_9_gram24_checked : box6980_9_gram24.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram18_right = true :=
  Tree.checkToFrom_split_eq box6980_9_gram24_run box6980_9_gram24_left_eq box6980_9_gram24_right_eq box6980_9_gram25_checked box6980_9_gram26_checked

def box6980_9_gram18 : Tree 12 := .split 1 0x4031 1 5 (-22146114117548) box6980_9_gram19 box6980_9_gram24
private theorem box6980_9_gram18_checked : box6980_9_gram18.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box6980_9_gram18_run box6980_9_gram18_left_eq box6980_9_gram18_right_eq box6980_9_gram19_checked box6980_9_gram24_checked

private def box6980_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram17_right.bind (run row6980Orientation.signs 7 0x9143548693849041843140316430))).map Grid.toRows)
private def box6980_9_gram29_run0 : Option (Grid 12) := box6980_9_gram29_run0Rows.map Grid.ofRows
private theorem box6980_9_gram29_run0_eq : (box6980_9_gram17_right.bind (run row6980Orientation.signs 7 0x9143548693849041843140316430)) = box6980_9_gram29_run0 := by decide +kernel

private theorem box6980_9_gram29_run : box6980_9_gram17_right.bind (run row6980Orientation.signs 7 0x9143548693849041843140316430) = box6980_9_gram29_run0 :=
  box6980_9_gram29_run0_eq

private def box6980_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram29_run0 0 0 1 5 (-22146114117548) false).map Grid.toRows)
private def box6980_9_gram29_left : Option (Grid 12) := box6980_9_gram29_leftRows.map Grid.ofRows
private theorem box6980_9_gram29_left_eq : splitChild? row6980Orientation.signs box6980_9_gram29_run0 0 0 1 5 (-22146114117548) false = box6980_9_gram29_left := by decide +kernel

private def box6980_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram29_run0 0 0 1 5 (-22146114117548) true).map Grid.toRows)
private def box6980_9_gram29_right : Option (Grid 12) := box6980_9_gram29_rightRows.map Grid.ofRows
private theorem box6980_9_gram29_right_eq : splitChild? row6980Orientation.signs box6980_9_gram29_run0 0 0 1 5 (-22146114117548) true = box6980_9_gram29_right := by decide +kernel

private def box6980_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram29_left.bind (run row6980Orientation.signs 8 0x905454939543904390729052546164b9978596859385928595436521b47021705498938586737063745395437651645172519541543150316521))).map Grid.toRows)
private def box6980_9_gram30_run0 : Option (Grid 12) := box6980_9_gram30_run0Rows.map Grid.ofRows
private theorem box6980_9_gram30_run0_eq : (box6980_9_gram29_left.bind (run row6980Orientation.signs 8 0x905454939543904390729052546164b9978596859385928595436521b47021705498938586737063745395437651645172519541543150316521)) = box6980_9_gram30_run0 := by decide +kernel

private def box6980_9_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram30_run0.bind (run row6980Orientation.signs 8 0x905454939543904390729052546164b9978596859385928595436521b470217054989385867370637453))).map Grid.toRows)
private def box6980_9_gram30_run8 : Option (Grid 12) := box6980_9_gram30_run8Rows.map Grid.ofRows
private theorem box6980_9_gram30_run8_eq : (box6980_9_gram30_run0.bind (run row6980Orientation.signs 8 0x905454939543904390729052546164b9978596859385928595436521b470217054989385867370637453)) = box6980_9_gram30_run8 := by decide +kernel

private def box6980_9_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram30_run8.bind (run row6980Orientation.signs 8 0x905454939543904390729052546164b997859685938592859543))).map Grid.toRows)
private def box6980_9_gram30_run16 : Option (Grid 12) := box6980_9_gram30_run16Rows.map Grid.ofRows
private theorem box6980_9_gram30_run16_eq : (box6980_9_gram30_run8.bind (run row6980Orientation.signs 8 0x905454939543904390729052546164b997859685938592859543)) = box6980_9_gram30_run16 := by decide +kernel

private def box6980_9_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram30_run16.bind (run row6980Orientation.signs 5 0x90545493954390439072))).map Grid.toRows)
private def box6980_9_gram30_run24 : Option (Grid 12) := box6980_9_gram30_run24Rows.map Grid.ofRows
private theorem box6980_9_gram30_run24_eq : (box6980_9_gram30_run16.bind (run row6980Orientation.signs 5 0x90545493954390439072)) = box6980_9_gram30_run24 := by decide +kernel

private theorem box6980_9_gram30_run : box6980_9_gram29_left.bind (run row6980Orientation.signs 29 0x905454939543904390729052546164b9978596859385928595436521b47021705498938586737063745395437651645172519541543150316521) = box6980_9_gram30_run24 :=
  run_from_eq row6980Orientation.signs 8 21 0x905454939543904390729052546164b9978596859385928595436521b47021705498938586737063745395437651645172519541543150316521 box6980_9_gram30_run0_eq (run_from_eq row6980Orientation.signs 8 13 0x905454939543904390729052546164b9978596859385928595436521b470217054989385867370637453 box6980_9_gram30_run8_eq (run_from_eq row6980Orientation.signs 8 5 0x905454939543904390729052546164b997859685938592859543 box6980_9_gram30_run16_eq (box6980_9_gram30_run24_eq)))

def box6980_9_gram30 : Tree 12 := .close 29 0x905454939543904390729052546164b9978596859385928595436521b47021705498938586737063745395437651645172519541543150316521
private theorem box6980_9_gram30_checked : box6980_9_gram30.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box6980_9_gram30_run (by decide +kernel)

private def box6980_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram29_right.bind (run row6980Orientation.signs 8 0x84528461546142618490423064b94298968582659543904390729052907132616451725195416521b47082702170549897859385928586737063954391725072b0627651725121705498b28697859385867370636153954376517451725195415431))).map Grid.toRows)
private def box6980_9_gram31_run0 : Option (Grid 12) := box6980_9_gram31_run0Rows.map Grid.ofRows
private theorem box6980_9_gram31_run0_eq : (box6980_9_gram29_right.bind (run row6980Orientation.signs 8 0x84528461546142618490423064b94298968582659543904390729052907132616451725195416521b47082702170549897859385928586737063954391725072b0627651725121705498b28697859385867370636153954376517451725195415431)) = box6980_9_gram31_run0 := by decide +kernel

private def box6980_9_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram31_run0.bind (run row6980Orientation.signs 8 0x84528461546142618490423064b94298968582659543904390729052907132616451725195416521b47082702170549897859385928586737063954391725072b0627651725121705498b286978593858673))).map Grid.toRows)
private def box6980_9_gram31_run8 : Option (Grid 12) := box6980_9_gram31_run8Rows.map Grid.ofRows
private theorem box6980_9_gram31_run8_eq : (box6980_9_gram31_run0.bind (run row6980Orientation.signs 8 0x84528461546142618490423064b94298968582659543904390729052907132616451725195416521b47082702170549897859385928586737063954391725072b0627651725121705498b286978593858673)) = box6980_9_gram31_run8 := by decide +kernel

private def box6980_9_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram31_run8.bind (run row6980Orientation.signs 8 0x84528461546142618490423064b94298968582659543904390729052907132616451725195416521b47082702170549897859385928586737063954391725072b062))).map Grid.toRows)
private def box6980_9_gram31_run16 : Option (Grid 12) := box6980_9_gram31_run16Rows.map Grid.ofRows
private theorem box6980_9_gram31_run16_eq : (box6980_9_gram31_run8.bind (run row6980Orientation.signs 8 0x84528461546142618490423064b94298968582659543904390729052907132616451725195416521b47082702170549897859385928586737063954391725072b062)) = box6980_9_gram31_run16 := by decide +kernel

private def box6980_9_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram31_run16.bind (run row6980Orientation.signs 8 0x84528461546142618490423064b94298968582659543904390729052907132616451725195416521b4708270217054989785))).map Grid.toRows)
private def box6980_9_gram31_run24 : Option (Grid 12) := box6980_9_gram31_run24Rows.map Grid.ofRows
private theorem box6980_9_gram31_run24_eq : (box6980_9_gram31_run16.bind (run row6980Orientation.signs 8 0x84528461546142618490423064b94298968582659543904390729052907132616451725195416521b4708270217054989785)) = box6980_9_gram31_run24 := by decide +kernel

private def box6980_9_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram31_run24.bind (run row6980Orientation.signs 8 0x84528461546142618490423064b94298968582659543904390729052907132616451))).map Grid.toRows)
private def box6980_9_gram31_run32 : Option (Grid 12) := box6980_9_gram31_run32Rows.map Grid.ofRows
private theorem box6980_9_gram31_run32_eq : (box6980_9_gram31_run24.bind (run row6980Orientation.signs 8 0x84528461546142618490423064b94298968582659543904390729052907132616451)) = box6980_9_gram31_run32 := by decide +kernel

private def box6980_9_gram31_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram31_run32.bind (run row6980Orientation.signs 8 0x84528461546142618490423064b942989685))).map Grid.toRows)
private def box6980_9_gram31_run40 : Option (Grid 12) := box6980_9_gram31_run40Rows.map Grid.ofRows
private theorem box6980_9_gram31_run40_eq : (box6980_9_gram31_run32.bind (run row6980Orientation.signs 8 0x84528461546142618490423064b942989685)) = box6980_9_gram31_run40 := by decide +kernel

private def box6980_9_gram31_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram31_run40.bind (run row6980Orientation.signs 1 0x8452))).map Grid.toRows)
private def box6980_9_gram31_run48 : Option (Grid 12) := box6980_9_gram31_run48Rows.map Grid.ofRows
private theorem box6980_9_gram31_run48_eq : (box6980_9_gram31_run40.bind (run row6980Orientation.signs 1 0x8452)) = box6980_9_gram31_run48 := by decide +kernel

private theorem box6980_9_gram31_run : box6980_9_gram29_right.bind (run row6980Orientation.signs 49 0x84528461546142618490423064b94298968582659543904390729052907132616451725195416521b47082702170549897859385928586737063954391725072b0627651725121705498b28697859385867370636153954376517451725195415431) = box6980_9_gram31_run48 :=
  run_from_eq row6980Orientation.signs 8 41 0x84528461546142618490423064b94298968582659543904390729052907132616451725195416521b47082702170549897859385928586737063954391725072b0627651725121705498b28697859385867370636153954376517451725195415431 box6980_9_gram31_run0_eq (run_from_eq row6980Orientation.signs 8 33 0x84528461546142618490423064b94298968582659543904390729052907132616451725195416521b47082702170549897859385928586737063954391725072b0627651725121705498b286978593858673 box6980_9_gram31_run8_eq (run_from_eq row6980Orientation.signs 8 25 0x84528461546142618490423064b94298968582659543904390729052907132616451725195416521b47082702170549897859385928586737063954391725072b062 box6980_9_gram31_run16_eq (run_from_eq row6980Orientation.signs 8 17 0x84528461546142618490423064b94298968582659543904390729052907132616451725195416521b4708270217054989785 box6980_9_gram31_run24_eq (run_from_eq row6980Orientation.signs 8 9 0x84528461546142618490423064b94298968582659543904390729052907132616451 box6980_9_gram31_run32_eq (run_from_eq row6980Orientation.signs 8 1 0x84528461546142618490423064b942989685 box6980_9_gram31_run40_eq (box6980_9_gram31_run48_eq))))))

def box6980_9_gram31 : Tree 12 := .close 49 0x84528461546142618490423064b94298968582659543904390729052907132616451725195416521b47082702170549897859385928586737063954391725072b0627651725121705498b28697859385867370636153954376517451725195415431
private theorem box6980_9_gram31_checked : box6980_9_gram31.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box6980_9_gram31_run (by decide +kernel)

def box6980_9_gram29 : Tree 12 := .split 7 0x9143548693849041843140316430 1 5 (-22146114117548) box6980_9_gram30 box6980_9_gram31
private theorem box6980_9_gram29_checked : box6980_9_gram29.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box6980_9_gram29_run box6980_9_gram29_left_eq box6980_9_gram29_right_eq box6980_9_gram30_checked box6980_9_gram31_checked

def box6980_9_gram17 : Tree 12 := .split 16 0xb062b28692868270725142702170748360838673706376518431875381536153 3 4 (45885312588718) box6980_9_gram18 box6980_9_gram29
private theorem box6980_9_gram17_checked : box6980_9_gram17.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box6980_9_gram17_run box6980_9_gram17_left_eq box6980_9_gram17_right_eq box6980_9_gram18_checked box6980_9_gram29_checked

def box6980_9_gram15 : Tree 12 := .split 3 0x4210a1745361 3 5 (-102932177941807) box6980_9_gram16 box6980_9_gram17
private theorem box6980_9_gram15_checked : box6980_9_gram15.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box6980_9_gram15_run box6980_9_gram15_left_eq box6980_9_gram15_right_eq box6980_9_gram16_checked box6980_9_gram17_checked

private def box6980_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram14_right.bind (run row6980Orientation.signs 8 0xb162b1522170b586b286867370637152765172518270217071527251217070638753615376517251715253612170421070636153536176517251217070636153536176517251))).map Grid.toRows)
private def box6980_9_gram32_run0 : Option (Grid 12) := box6980_9_gram32_run0Rows.map Grid.ofRows
private theorem box6980_9_gram32_run0_eq : (box6980_9_gram14_right.bind (run row6980Orientation.signs 8 0xb162b1522170b586b286867370637152765172518270217071527251217070638753615376517251715253612170421070636153536176517251217070636153536176517251)) = box6980_9_gram32_run0 := by decide +kernel

private def box6980_9_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram32_run0.bind (run row6980Orientation.signs 8 0xb162b1522170b586b2868673706371527651725182702170715272512170706387536153765172517152536121704210706361535361))).map Grid.toRows)
private def box6980_9_gram32_run8 : Option (Grid 12) := box6980_9_gram32_run8Rows.map Grid.ofRows
private theorem box6980_9_gram32_run8_eq : (box6980_9_gram32_run0.bind (run row6980Orientation.signs 8 0xb162b1522170b586b2868673706371527651725182702170715272512170706387536153765172517152536121704210706361535361)) = box6980_9_gram32_run8 := by decide +kernel

private def box6980_9_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram32_run8.bind (run row6980Orientation.signs 8 0xb162b1522170b586b28686737063715276517251827021707152725121707063875361537651))).map Grid.toRows)
private def box6980_9_gram32_run16 : Option (Grid 12) := box6980_9_gram32_run16Rows.map Grid.ofRows
private theorem box6980_9_gram32_run16_eq : (box6980_9_gram32_run8.bind (run row6980Orientation.signs 8 0xb162b1522170b586b28686737063715276517251827021707152725121707063875361537651)) = box6980_9_gram32_run16 := by decide +kernel

private def box6980_9_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram32_run16.bind (run row6980Orientation.signs 8 0xb162b1522170b586b286867370637152765172518270))).map Grid.toRows)
private def box6980_9_gram32_run24 : Option (Grid 12) := box6980_9_gram32_run24Rows.map Grid.ofRows
private theorem box6980_9_gram32_run24_eq : (box6980_9_gram32_run16.bind (run row6980Orientation.signs 8 0xb162b1522170b586b286867370637152765172518270)) = box6980_9_gram32_run24 := by decide +kernel

private def box6980_9_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram32_run24.bind (run row6980Orientation.signs 3 0xb162b1522170))).map Grid.toRows)
private def box6980_9_gram32_run32 : Option (Grid 12) := box6980_9_gram32_run32Rows.map Grid.ofRows
private theorem box6980_9_gram32_run32_eq : (box6980_9_gram32_run24.bind (run row6980Orientation.signs 3 0xb162b1522170)) = box6980_9_gram32_run32 := by decide +kernel

private theorem box6980_9_gram32_run : box6980_9_gram14_right.bind (run row6980Orientation.signs 35 0xb162b1522170b586b286867370637152765172518270217071527251217070638753615376517251715253612170421070636153536176517251217070636153536176517251) = box6980_9_gram32_run32 :=
  run_from_eq row6980Orientation.signs 8 27 0xb162b1522170b586b286867370637152765172518270217071527251217070638753615376517251715253612170421070636153536176517251217070636153536176517251 box6980_9_gram32_run0_eq (run_from_eq row6980Orientation.signs 8 19 0xb162b1522170b586b2868673706371527651725182702170715272512170706387536153765172517152536121704210706361535361 box6980_9_gram32_run8_eq (run_from_eq row6980Orientation.signs 8 11 0xb162b1522170b586b28686737063715276517251827021707152725121707063875361537651 box6980_9_gram32_run16_eq (run_from_eq row6980Orientation.signs 8 3 0xb162b1522170b586b286867370637152765172518270 box6980_9_gram32_run24_eq (box6980_9_gram32_run32_eq))))

private def box6980_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram32_run32 0 0 3 4 (45885312588718) false).map Grid.toRows)
private def box6980_9_gram32_left : Option (Grid 12) := box6980_9_gram32_leftRows.map Grid.ofRows
private theorem box6980_9_gram32_left_eq : splitChild? row6980Orientation.signs box6980_9_gram32_run32 0 0 3 4 (45885312588718) false = box6980_9_gram32_left := by decide +kernel

private def box6980_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram32_run32 0 0 3 4 (45885312588718) true).map Grid.toRows)
private def box6980_9_gram32_right : Option (Grid 12) := box6980_9_gram32_rightRows.map Grid.ofRows
private theorem box6980_9_gram32_right_eq : splitChild? row6980Orientation.signs box6980_9_gram32_run32 0 0 3 4 (45885312588718) true = box6980_9_gram32_right := by decide +kernel

private def box6980_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram32_left.bind (run row6980Orientation.signs 1 0x4031))).map Grid.toRows)
private def box6980_9_gram33_run0 : Option (Grid 12) := box6980_9_gram33_run0Rows.map Grid.ofRows
private theorem box6980_9_gram33_run0_eq : (box6980_9_gram32_left.bind (run row6980Orientation.signs 1 0x4031)) = box6980_9_gram33_run0 := by decide +kernel

private theorem box6980_9_gram33_run : box6980_9_gram32_left.bind (run row6980Orientation.signs 1 0x4031) = box6980_9_gram33_run0 :=
  box6980_9_gram33_run0_eq

private def box6980_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram33_run0 0 0 3 5 (-92085314539622) false).map Grid.toRows)
private def box6980_9_gram33_left : Option (Grid 12) := box6980_9_gram33_leftRows.map Grid.ofRows
private theorem box6980_9_gram33_left_eq : splitChild? row6980Orientation.signs box6980_9_gram33_run0 0 0 3 5 (-92085314539622) false = box6980_9_gram33_left := by decide +kernel

private def box6980_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram33_run0 0 0 3 5 (-92085314539622) true).map Grid.toRows)
private def box6980_9_gram33_right : Option (Grid 12) := box6980_9_gram33_rightRows.map Grid.ofRows
private theorem box6980_9_gram33_right_eq : splitChild? row6980Orientation.signs box6980_9_gram33_run0 0 0 3 5 (-92085314539622) true = box6980_9_gram33_right := by decide +kernel

private def box6980_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram33_left.bind (run row6980Orientation.signs 8 0x6510615350626052536150616531603151636153))).map Grid.toRows)
private def box6980_9_gram34_run0 : Option (Grid 12) := box6980_9_gram34_run0Rows.map Grid.ofRows
private theorem box6980_9_gram34_run0_eq : (box6980_9_gram33_left.bind (run row6980Orientation.signs 8 0x6510615350626052536150616531603151636153)) = box6980_9_gram34_run0 := by decide +kernel

private def box6980_9_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram34_run0.bind (run row6980Orientation.signs 2 0x65106153))).map Grid.toRows)
private def box6980_9_gram34_run8 : Option (Grid 12) := box6980_9_gram34_run8Rows.map Grid.ofRows
private theorem box6980_9_gram34_run8_eq : (box6980_9_gram34_run0.bind (run row6980Orientation.signs 2 0x65106153)) = box6980_9_gram34_run8 := by decide +kernel

private theorem box6980_9_gram34_run : box6980_9_gram33_left.bind (run row6980Orientation.signs 10 0x6510615350626052536150616531603151636153) = box6980_9_gram34_run8 :=
  run_from_eq row6980Orientation.signs 8 2 0x6510615350626052536150616531603151636153 box6980_9_gram34_run0_eq (box6980_9_gram34_run8_eq)

def box6980_9_gram34 : Tree 12 := .close 10 0x6510615350626052536150616531603151636153
private theorem box6980_9_gram34_checked : box6980_9_gram34.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram33_left = true :=
  Tree.checkToFrom_close_eq box6980_9_gram34_run (by decide +kernel)

private def box6980_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram33_right.bind (run row6980Orientation.signs 8 0x71527251217071527251217070638753765371536153))).map Grid.toRows)
private def box6980_9_gram35_run0 : Option (Grid 12) := box6980_9_gram35_run0Rows.map Grid.ofRows
private theorem box6980_9_gram35_run0_eq : (box6980_9_gram33_right.bind (run row6980Orientation.signs 8 0x71527251217071527251217070638753765371536153)) = box6980_9_gram35_run0 := by decide +kernel

private def box6980_9_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram35_run0.bind (run row6980Orientation.signs 3 0x715272512170))).map Grid.toRows)
private def box6980_9_gram35_run8 : Option (Grid 12) := box6980_9_gram35_run8Rows.map Grid.ofRows
private theorem box6980_9_gram35_run8_eq : (box6980_9_gram35_run0.bind (run row6980Orientation.signs 3 0x715272512170)) = box6980_9_gram35_run8 := by decide +kernel

private theorem box6980_9_gram35_run : box6980_9_gram33_right.bind (run row6980Orientation.signs 11 0x71527251217071527251217070638753765371536153) = box6980_9_gram35_run8 :=
  run_from_eq row6980Orientation.signs 8 3 0x71527251217071527251217070638753765371536153 box6980_9_gram35_run0_eq (box6980_9_gram35_run8_eq)

private def box6980_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram35_run8 0 0 1 5 (5525065198051) false).map Grid.toRows)
private def box6980_9_gram35_left : Option (Grid 12) := box6980_9_gram35_leftRows.map Grid.ofRows
private theorem box6980_9_gram35_left_eq : splitChild? row6980Orientation.signs box6980_9_gram35_run8 0 0 1 5 (5525065198051) false = box6980_9_gram35_left := by decide +kernel

private def box6980_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram35_run8 0 0 1 5 (5525065198051) true).map Grid.toRows)
private def box6980_9_gram35_right : Option (Grid 12) := box6980_9_gram35_rightRows.map Grid.ofRows
private theorem box6980_9_gram35_right_eq : splitChild? row6980Orientation.signs box6980_9_gram35_run8 0 0 1 5 (5525065198051) true = box6980_9_gram35_right := by decide +kernel

private def box6980_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram35_left.bind (run row6980Orientation.signs 8 0xb2a1a271b2612170a2b6a1b6b165b1a4a1747063a172b5627152b432a65176517251325174312170423042a7a2b6b2863275b3657152b5a1a571a651725174316521a27082702170b376a176b165b1a4a17486737063b5627152a571a071a65176517251743165212170a174748370637152a57176517251843174312170a174718370638153715260527651725150312170))).map Grid.toRows)
private def box6980_9_gram36_run0 : Option (Grid 12) := box6980_9_gram36_run0Rows.map Grid.ofRows
private theorem box6980_9_gram36_run0_eq : (box6980_9_gram35_left.bind (run row6980Orientation.signs 8 0xb2a1a271b2612170a2b6a1b6b165b1a4a1747063a172b5627152b432a65176517251325174312170423042a7a2b6b2863275b3657152b5a1a571a651725174316521a27082702170b376a176b165b1a4a17486737063b5627152a571a071a65176517251743165212170a174748370637152a57176517251843174312170a174718370638153715260527651725150312170)) = box6980_9_gram36_run0 := by decide +kernel

private def box6980_9_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram36_run0.bind (run row6980Orientation.signs 8 0xb2a1a271b2612170a2b6a1b6b165b1a4a1747063a172b5627152b432a65176517251325174312170423042a7a2b6b2863275b3657152b5a1a571a651725174316521a27082702170b376a176b165b1a4a17486737063b5627152a571a071a65176517251743165212170a174748370637152a57176517251843174312170a1747183))).map Grid.toRows)
private def box6980_9_gram36_run8 : Option (Grid 12) := box6980_9_gram36_run8Rows.map Grid.ofRows
private theorem box6980_9_gram36_run8_eq : (box6980_9_gram36_run0.bind (run row6980Orientation.signs 8 0xb2a1a271b2612170a2b6a1b6b165b1a4a1747063a172b5627152b432a65176517251325174312170423042a7a2b6b2863275b3657152b5a1a571a651725174316521a27082702170b376a176b165b1a4a17486737063b5627152a571a071a65176517251743165212170a174748370637152a57176517251843174312170a1747183)) = box6980_9_gram36_run8 := by decide +kernel

private def box6980_9_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram36_run8.bind (run row6980Orientation.signs 8 0xb2a1a271b2612170a2b6a1b6b165b1a4a1747063a172b5627152b432a65176517251325174312170423042a7a2b6b2863275b3657152b5a1a571a651725174316521a27082702170b376a176b165b1a4a17486737063b5627152a571a071a65176517251743165212170a174748370637152))).map Grid.toRows)
private def box6980_9_gram36_run16 : Option (Grid 12) := box6980_9_gram36_run16Rows.map Grid.ofRows
private theorem box6980_9_gram36_run16_eq : (box6980_9_gram36_run8.bind (run row6980Orientation.signs 8 0xb2a1a271b2612170a2b6a1b6b165b1a4a1747063a172b5627152b432a65176517251325174312170423042a7a2b6b2863275b3657152b5a1a571a651725174316521a27082702170b376a176b165b1a4a17486737063b5627152a571a071a65176517251743165212170a174748370637152)) = box6980_9_gram36_run16 := by decide +kernel

private def box6980_9_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram36_run16.bind (run row6980Orientation.signs 8 0xb2a1a271b2612170a2b6a1b6b165b1a4a1747063a172b5627152b432a65176517251325174312170423042a7a2b6b2863275b3657152b5a1a571a651725174316521a27082702170b376a176b165b1a4a17486737063b5627152a571a071a6517651))).map Grid.toRows)
private def box6980_9_gram36_run24 : Option (Grid 12) := box6980_9_gram36_run24Rows.map Grid.ofRows
private theorem box6980_9_gram36_run24_eq : (box6980_9_gram36_run16.bind (run row6980Orientation.signs 8 0xb2a1a271b2612170a2b6a1b6b165b1a4a1747063a172b5627152b432a65176517251325174312170423042a7a2b6b2863275b3657152b5a1a571a651725174316521a27082702170b376a176b165b1a4a17486737063b5627152a571a071a6517651)) = box6980_9_gram36_run24 := by decide +kernel

private def box6980_9_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram36_run24.bind (run row6980Orientation.signs 8 0xb2a1a271b2612170a2b6a1b6b165b1a4a1747063a172b5627152b432a65176517251325174312170423042a7a2b6b2863275b3657152b5a1a571a651725174316521a27082702170b376a176b165b1a4a174))).map Grid.toRows)
private def box6980_9_gram36_run32 : Option (Grid 12) := box6980_9_gram36_run32Rows.map Grid.ofRows
private theorem box6980_9_gram36_run32_eq : (box6980_9_gram36_run24.bind (run row6980Orientation.signs 8 0xb2a1a271b2612170a2b6a1b6b165b1a4a1747063a172b5627152b432a65176517251325174312170423042a7a2b6b2863275b3657152b5a1a571a651725174316521a27082702170b376a176b165b1a4a174)) = box6980_9_gram36_run32 := by decide +kernel

private def box6980_9_gram36_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram36_run32.bind (run row6980Orientation.signs 8 0xb2a1a271b2612170a2b6a1b6b165b1a4a1747063a172b5627152b432a65176517251325174312170423042a7a2b6b2863275b3657152b5a1a571a651725174316521))).map Grid.toRows)
private def box6980_9_gram36_run40 : Option (Grid 12) := box6980_9_gram36_run40Rows.map Grid.ofRows
private theorem box6980_9_gram36_run40_eq : (box6980_9_gram36_run32.bind (run row6980Orientation.signs 8 0xb2a1a271b2612170a2b6a1b6b165b1a4a1747063a172b5627152b432a65176517251325174312170423042a7a2b6b2863275b3657152b5a1a571a651725174316521)) = box6980_9_gram36_run40 := by decide +kernel

private def box6980_9_gram36_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram36_run40.bind (run row6980Orientation.signs 8 0xb2a1a271b2612170a2b6a1b6b165b1a4a1747063a172b5627152b432a65176517251325174312170423042a7a2b6b2863275))).map Grid.toRows)
private def box6980_9_gram36_run48 : Option (Grid 12) := box6980_9_gram36_run48Rows.map Grid.ofRows
private theorem box6980_9_gram36_run48_eq : (box6980_9_gram36_run40.bind (run row6980Orientation.signs 8 0xb2a1a271b2612170a2b6a1b6b165b1a4a1747063a172b5627152b432a65176517251325174312170423042a7a2b6b2863275)) = box6980_9_gram36_run48 := by decide +kernel

private def box6980_9_gram36_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram36_run48.bind (run row6980Orientation.signs 8 0xb2a1a271b2612170a2b6a1b6b165b1a4a1747063a172b5627152b432a65176517251))).map Grid.toRows)
private def box6980_9_gram36_run56 : Option (Grid 12) := box6980_9_gram36_run56Rows.map Grid.ofRows
private theorem box6980_9_gram36_run56_eq : (box6980_9_gram36_run48.bind (run row6980Orientation.signs 8 0xb2a1a271b2612170a2b6a1b6b165b1a4a1747063a172b5627152b432a65176517251)) = box6980_9_gram36_run56 := by decide +kernel

private def box6980_9_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram36_run56.bind (run row6980Orientation.signs 8 0xb2a1a271b2612170a2b6a1b6b165b1a4a174))).map Grid.toRows)
private def box6980_9_gram36_run64 : Option (Grid 12) := box6980_9_gram36_run64Rows.map Grid.ofRows
private theorem box6980_9_gram36_run64_eq : (box6980_9_gram36_run56.bind (run row6980Orientation.signs 8 0xb2a1a271b2612170a2b6a1b6b165b1a4a174)) = box6980_9_gram36_run64 := by decide +kernel

private def box6980_9_gram36_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram36_run64.bind (run row6980Orientation.signs 1 0xb2a1))).map Grid.toRows)
private def box6980_9_gram36_run72 : Option (Grid 12) := box6980_9_gram36_run72Rows.map Grid.ofRows
private theorem box6980_9_gram36_run72_eq : (box6980_9_gram36_run64.bind (run row6980Orientation.signs 1 0xb2a1)) = box6980_9_gram36_run72 := by decide +kernel

private theorem box6980_9_gram36_run : box6980_9_gram35_left.bind (run row6980Orientation.signs 73 0xb2a1a271b2612170a2b6a1b6b165b1a4a1747063a172b5627152b432a65176517251325174312170423042a7a2b6b2863275b3657152b5a1a571a651725174316521a27082702170b376a176b165b1a4a17486737063b5627152a571a071a65176517251743165212170a174748370637152a57176517251843174312170a174718370638153715260527651725150312170) = box6980_9_gram36_run72 :=
  run_from_eq row6980Orientation.signs 8 65 0xb2a1a271b2612170a2b6a1b6b165b1a4a1747063a172b5627152b432a65176517251325174312170423042a7a2b6b2863275b3657152b5a1a571a651725174316521a27082702170b376a176b165b1a4a17486737063b5627152a571a071a65176517251743165212170a174748370637152a57176517251843174312170a174718370638153715260527651725150312170 box6980_9_gram36_run0_eq (run_from_eq row6980Orientation.signs 8 57 0xb2a1a271b2612170a2b6a1b6b165b1a4a1747063a172b5627152b432a65176517251325174312170423042a7a2b6b2863275b3657152b5a1a571a651725174316521a27082702170b376a176b165b1a4a17486737063b5627152a571a071a65176517251743165212170a174748370637152a57176517251843174312170a1747183 box6980_9_gram36_run8_eq (run_from_eq row6980Orientation.signs 8 49 0xb2a1a271b2612170a2b6a1b6b165b1a4a1747063a172b5627152b432a65176517251325174312170423042a7a2b6b2863275b3657152b5a1a571a651725174316521a27082702170b376a176b165b1a4a17486737063b5627152a571a071a65176517251743165212170a174748370637152 box6980_9_gram36_run16_eq (run_from_eq row6980Orientation.signs 8 41 0xb2a1a271b2612170a2b6a1b6b165b1a4a1747063a172b5627152b432a65176517251325174312170423042a7a2b6b2863275b3657152b5a1a571a651725174316521a27082702170b376a176b165b1a4a17486737063b5627152a571a071a6517651 box6980_9_gram36_run24_eq (run_from_eq row6980Orientation.signs 8 33 0xb2a1a271b2612170a2b6a1b6b165b1a4a1747063a172b5627152b432a65176517251325174312170423042a7a2b6b2863275b3657152b5a1a571a651725174316521a27082702170b376a176b165b1a4a174 box6980_9_gram36_run32_eq (run_from_eq row6980Orientation.signs 8 25 0xb2a1a271b2612170a2b6a1b6b165b1a4a1747063a172b5627152b432a65176517251325174312170423042a7a2b6b2863275b3657152b5a1a571a651725174316521 box6980_9_gram36_run40_eq (run_from_eq row6980Orientation.signs 8 17 0xb2a1a271b2612170a2b6a1b6b165b1a4a1747063a172b5627152b432a65176517251325174312170423042a7a2b6b2863275 box6980_9_gram36_run48_eq (run_from_eq row6980Orientation.signs 8 9 0xb2a1a271b2612170a2b6a1b6b165b1a4a1747063a172b5627152b432a65176517251 box6980_9_gram36_run56_eq (run_from_eq row6980Orientation.signs 8 1 0xb2a1a271b2612170a2b6a1b6b165b1a4a174 box6980_9_gram36_run64_eq (box6980_9_gram36_run72_eq)))))))))

def box6980_9_gram36 : Tree 12 := .close 73 0xb2a1a271b2612170a2b6a1b6b165b1a4a1747063a172b5627152b432a65176517251325174312170423042a7a2b6b2863275b3657152b5a1a571a651725174316521a27082702170b376a176b165b1a4a17486737063b5627152a571a071a65176517251743165212170a174748370637152a57176517251843174312170a174718370638153715260527651725150312170
private theorem box6980_9_gram36_checked : box6980_9_gram36.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box6980_9_gram36_run (by decide +kernel)

private def box6980_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram35_right.bind (run row6980Orientation.signs 8 0x6210217571636153615260527251605150316521))).map Grid.toRows)
private def box6980_9_gram37_run0 : Option (Grid 12) := box6980_9_gram37_run0Rows.map Grid.ofRows
private theorem box6980_9_gram37_run0_eq : (box6980_9_gram35_right.bind (run row6980Orientation.signs 8 0x6210217571636153615260527251605150316521)) = box6980_9_gram37_run0 := by decide +kernel

private def box6980_9_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram37_run0.bind (run row6980Orientation.signs 2 0x62102175))).map Grid.toRows)
private def box6980_9_gram37_run8 : Option (Grid 12) := box6980_9_gram37_run8Rows.map Grid.ofRows
private theorem box6980_9_gram37_run8_eq : (box6980_9_gram37_run0.bind (run row6980Orientation.signs 2 0x62102175)) = box6980_9_gram37_run8 := by decide +kernel

private theorem box6980_9_gram37_run : box6980_9_gram35_right.bind (run row6980Orientation.signs 10 0x6210217571636153615260527251605150316521) = box6980_9_gram37_run8 :=
  run_from_eq row6980Orientation.signs 8 2 0x6210217571636153615260527251605150316521 box6980_9_gram37_run0_eq (box6980_9_gram37_run8_eq)

def box6980_9_gram37 : Tree 12 := .close 10 0x6210217571636153615260527251605150316521
private theorem box6980_9_gram37_checked : box6980_9_gram37.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box6980_9_gram37_run (by decide +kernel)

def box6980_9_gram35 : Tree 12 := .split 11 0x71527251217071527251217070638753765371536153 1 5 (5525065198051) box6980_9_gram36 box6980_9_gram37
private theorem box6980_9_gram35_checked : box6980_9_gram35.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram33_right = true :=
  Tree.checkToFrom_split_eq box6980_9_gram35_run box6980_9_gram35_left_eq box6980_9_gram35_right_eq box6980_9_gram36_checked box6980_9_gram37_checked

def box6980_9_gram33 : Tree 12 := .split 1 0x4031 3 5 (-92085314539622) box6980_9_gram34 box6980_9_gram35
private theorem box6980_9_gram33_checked : box6980_9_gram33.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram32_left = true :=
  Tree.checkToFrom_split_eq box6980_9_gram33_run box6980_9_gram33_left_eq box6980_9_gram33_right_eq box6980_9_gram34_checked box6980_9_gram35_checked

private def box6980_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram32_right.bind (run row6980Orientation.signs 8 0x64baa571a6517152a571b4702170a174b0627152b4616451725160515431542142707430b165b56240316521))).map Grid.toRows)
private def box6980_9_gram38_run0 : Option (Grid 12) := box6980_9_gram38_run0Rows.map Grid.ofRows
private theorem box6980_9_gram38_run0_eq : (box6980_9_gram32_right.bind (run row6980Orientation.signs 8 0x64baa571a6517152a571b4702170a174b0627152b4616451725160515431542142707430b165b56240316521)) = box6980_9_gram38_run0 := by decide +kernel

private def box6980_9_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram38_run0.bind (run row6980Orientation.signs 8 0x64baa571a6517152a571b4702170a174b0627152b461645172516051))).map Grid.toRows)
private def box6980_9_gram38_run8 : Option (Grid 12) := box6980_9_gram38_run8Rows.map Grid.ofRows
private theorem box6980_9_gram38_run8_eq : (box6980_9_gram38_run0.bind (run row6980Orientation.signs 8 0x64baa571a6517152a571b4702170a174b0627152b461645172516051)) = box6980_9_gram38_run8 := by decide +kernel

private def box6980_9_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram38_run8.bind (run row6980Orientation.signs 6 0x64baa571a6517152a571b470))).map Grid.toRows)
private def box6980_9_gram38_run16 : Option (Grid 12) := box6980_9_gram38_run16Rows.map Grid.ofRows
private theorem box6980_9_gram38_run16_eq : (box6980_9_gram38_run8.bind (run row6980Orientation.signs 6 0x64baa571a6517152a571b470)) = box6980_9_gram38_run16 := by decide +kernel

private theorem box6980_9_gram38_run : box6980_9_gram32_right.bind (run row6980Orientation.signs 22 0x64baa571a6517152a571b4702170a174b0627152b4616451725160515431542142707430b165b56240316521) = box6980_9_gram38_run16 :=
  run_from_eq row6980Orientation.signs 8 14 0x64baa571a6517152a571b4702170a174b0627152b4616451725160515431542142707430b165b56240316521 box6980_9_gram38_run0_eq (run_from_eq row6980Orientation.signs 8 6 0x64baa571a6517152a571b4702170a174b0627152b461645172516051 box6980_9_gram38_run8_eq (box6980_9_gram38_run16_eq))

private def box6980_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram38_run16 0 0 3 5 (-92085314539622) false).map Grid.toRows)
private def box6980_9_gram38_left : Option (Grid 12) := box6980_9_gram38_leftRows.map Grid.ofRows
private theorem box6980_9_gram38_left_eq : splitChild? row6980Orientation.signs box6980_9_gram38_run16 0 0 3 5 (-92085314539622) false = box6980_9_gram38_left := by decide +kernel

private def box6980_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_9_gram38_run16 0 0 3 5 (-92085314539622) true).map Grid.toRows)
private def box6980_9_gram38_right : Option (Grid 12) := box6980_9_gram38_rightRows.map Grid.ofRows
private theorem box6980_9_gram38_right_eq : splitChild? row6980Orientation.signs box6980_9_gram38_run16 0 0 3 5 (-92085314539622) true = box6980_9_gram38_right := by decide +kernel

private def box6980_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram38_left.bind (run row6980Orientation.signs 8 0x6541546064bab4655163b562a65165315431))).map Grid.toRows)
private def box6980_9_gram39_run0 : Option (Grid 12) := box6980_9_gram39_run0Rows.map Grid.ofRows
private theorem box6980_9_gram39_run0_eq : (box6980_9_gram38_left.bind (run row6980Orientation.signs 8 0x6541546064bab4655163b562a65165315431)) = box6980_9_gram39_run0 := by decide +kernel

private def box6980_9_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram39_run0.bind (run row6980Orientation.signs 1 0x6541))).map Grid.toRows)
private def box6980_9_gram39_run8 : Option (Grid 12) := box6980_9_gram39_run8Rows.map Grid.ofRows
private theorem box6980_9_gram39_run8_eq : (box6980_9_gram39_run0.bind (run row6980Orientation.signs 1 0x6541)) = box6980_9_gram39_run8 := by decide +kernel

private theorem box6980_9_gram39_run : box6980_9_gram38_left.bind (run row6980Orientation.signs 9 0x6541546064bab4655163b562a65165315431) = box6980_9_gram39_run8 :=
  run_from_eq row6980Orientation.signs 8 1 0x6541546064bab4655163b562a65165315431 box6980_9_gram39_run0_eq (box6980_9_gram39_run8_eq)

def box6980_9_gram39 : Tree 12 := .close 9 0x6541546064bab4655163b562a65165315431
private theorem box6980_9_gram39_checked : box6980_9_gram39.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram38_left = true :=
  Tree.checkToFrom_close_eq box6980_9_gram39_run (by decide +kernel)

private def box6980_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram38_right.bind (run row6980Orientation.signs 8 0x654164bab465b562a6516521b470217064bab0627152a571a65172516521b4702170b286a174b0627152a571827021707430b286867370638753765371536153))).map Grid.toRows)
private def box6980_9_gram40_run0 : Option (Grid 12) := box6980_9_gram40_run0Rows.map Grid.ofRows
private theorem box6980_9_gram40_run0_eq : (box6980_9_gram38_right.bind (run row6980Orientation.signs 8 0x654164bab465b562a6516521b470217064bab0627152a571a65172516521b4702170b286a174b0627152a571827021707430b286867370638753765371536153)) = box6980_9_gram40_run0 := by decide +kernel

private def box6980_9_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram40_run0.bind (run row6980Orientation.signs 8 0x654164bab465b562a6516521b470217064bab0627152a571a65172516521b4702170b286a174b0627152a57182702170))).map Grid.toRows)
private def box6980_9_gram40_run8 : Option (Grid 12) := box6980_9_gram40_run8Rows.map Grid.ofRows
private theorem box6980_9_gram40_run8_eq : (box6980_9_gram40_run0.bind (run row6980Orientation.signs 8 0x654164bab465b562a6516521b470217064bab0627152a571a65172516521b4702170b286a174b0627152a57182702170)) = box6980_9_gram40_run8 := by decide +kernel

private def box6980_9_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram40_run8.bind (run row6980Orientation.signs 8 0x654164bab465b562a6516521b470217064bab0627152a571a65172516521b470))).map Grid.toRows)
private def box6980_9_gram40_run16 : Option (Grid 12) := box6980_9_gram40_run16Rows.map Grid.ofRows
private theorem box6980_9_gram40_run16_eq : (box6980_9_gram40_run8.bind (run row6980Orientation.signs 8 0x654164bab465b562a6516521b470217064bab0627152a571a65172516521b470)) = box6980_9_gram40_run16 := by decide +kernel

private def box6980_9_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_9_gram40_run16.bind (run row6980Orientation.signs 8 0x654164bab465b562a6516521b4702170))).map Grid.toRows)
private def box6980_9_gram40_run24 : Option (Grid 12) := box6980_9_gram40_run24Rows.map Grid.ofRows
private theorem box6980_9_gram40_run24_eq : (box6980_9_gram40_run16.bind (run row6980Orientation.signs 8 0x654164bab465b562a6516521b4702170)) = box6980_9_gram40_run24 := by decide +kernel

private theorem box6980_9_gram40_run : box6980_9_gram38_right.bind (run row6980Orientation.signs 32 0x654164bab465b562a6516521b470217064bab0627152a571a65172516521b4702170b286a174b0627152a571827021707430b286867370638753765371536153) = box6980_9_gram40_run24 :=
  run_from_eq row6980Orientation.signs 8 24 0x654164bab465b562a6516521b470217064bab0627152a571a65172516521b4702170b286a174b0627152a571827021707430b286867370638753765371536153 box6980_9_gram40_run0_eq (run_from_eq row6980Orientation.signs 8 16 0x654164bab465b562a6516521b470217064bab0627152a571a65172516521b4702170b286a174b0627152a57182702170 box6980_9_gram40_run8_eq (run_from_eq row6980Orientation.signs 8 8 0x654164bab465b562a6516521b470217064bab0627152a571a65172516521b470 box6980_9_gram40_run16_eq (box6980_9_gram40_run24_eq)))

def box6980_9_gram40 : Tree 12 := .close 32 0x654164bab465b562a6516521b470217064bab0627152a571a65172516521b4702170b286a174b0627152a571827021707430b286867370638753765371536153
private theorem box6980_9_gram40_checked : box6980_9_gram40.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram38_right = true :=
  Tree.checkToFrom_close_eq box6980_9_gram40_run (by decide +kernel)

def box6980_9_gram38 : Tree 12 := .split 22 0x64baa571a6517152a571b4702170a174b0627152b4616451725160515431542142707430b165b56240316521 3 5 (-92085314539622) box6980_9_gram39 box6980_9_gram40
private theorem box6980_9_gram38_checked : box6980_9_gram38.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram32_right = true :=
  Tree.checkToFrom_split_eq box6980_9_gram38_run box6980_9_gram38_left_eq box6980_9_gram38_right_eq box6980_9_gram39_checked box6980_9_gram40_checked

def box6980_9_gram32 : Tree 12 := .split 35 0xb162b1522170b586b286867370637152765172518270217071527251217070638753615376517251715253612170421070636153536176517251217070636153536176517251 3 4 (45885312588718) box6980_9_gram33 box6980_9_gram38
private theorem box6980_9_gram32_checked : box6980_9_gram32.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box6980_9_gram32_run box6980_9_gram32_left_eq box6980_9_gram32_right_eq box6980_9_gram33_checked box6980_9_gram38_checked

def box6980_9_gram14 : Tree 12 := .split 2 0x64314031 1 5 (-8310524459748) box6980_9_gram15 box6980_9_gram32
theorem box6980_9_gram14_checked : box6980_9_gram14.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box6980_9_gram14_run box6980_9_gram14_left_eq box6980_9_gram14_right_eq box6980_9_gram15_checked box6980_9_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
