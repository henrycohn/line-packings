module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box14.Bounds

/-! # Gram checks for row 6980 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram32_right.bind (run row6980Orientation.signs 8 0x8673706376535387b28672858265875365218270217053877285706387537653827053877285826570638753765365218270217053877285826570638753765365218270538770638753765353878753))).map Grid.toRows)
private def box6980_14_gram74_run0 : Option (Grid 12) := box6980_14_gram74_run0Rows.map Grid.ofRows
private theorem box6980_14_gram74_run0_eq : (box6980_14_gram32_right.bind (run row6980Orientation.signs 8 0x8673706376535387b28672858265875365218270217053877285706387537653827053877285826570638753765365218270217053877285826570638753765365218270538770638753765353878753)) = box6980_14_gram74_run0 := by decide +kernel

private def box6980_14_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram74_run0.bind (run row6980Orientation.signs 8 0x8673706376535387b286728582658753652182702170538772857063875376538270538772858265706387537653652182702170538772858265706387537653))).map Grid.toRows)
private def box6980_14_gram74_run8 : Option (Grid 12) := box6980_14_gram74_run8Rows.map Grid.ofRows
private theorem box6980_14_gram74_run8_eq : (box6980_14_gram74_run0.bind (run row6980Orientation.signs 8 0x8673706376535387b286728582658753652182702170538772857063875376538270538772858265706387537653652182702170538772858265706387537653)) = box6980_14_gram74_run8 := by decide +kernel

private def box6980_14_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram74_run8.bind (run row6980Orientation.signs 8 0x8673706376535387b2867285826587536521827021705387728570638753765382705387728582657063875376536521))).map Grid.toRows)
private def box6980_14_gram74_run16 : Option (Grid 12) := box6980_14_gram74_run16Rows.map Grid.ofRows
private theorem box6980_14_gram74_run16_eq : (box6980_14_gram74_run8.bind (run row6980Orientation.signs 8 0x8673706376535387b2867285826587536521827021705387728570638753765382705387728582657063875376536521)) = box6980_14_gram74_run16 := by decide +kernel

private def box6980_14_gram74_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram74_run16.bind (run row6980Orientation.signs 8 0x8673706376535387b28672858265875365218270217053877285706387537653))).map Grid.toRows)
private def box6980_14_gram74_run24 : Option (Grid 12) := box6980_14_gram74_run24Rows.map Grid.ofRows
private theorem box6980_14_gram74_run24_eq : (box6980_14_gram74_run16.bind (run row6980Orientation.signs 8 0x8673706376535387b28672858265875365218270217053877285706387537653)) = box6980_14_gram74_run24 := by decide +kernel

private def box6980_14_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram74_run24.bind (run row6980Orientation.signs 8 0x8673706376535387b286728582658753))).map Grid.toRows)
private def box6980_14_gram74_run32 : Option (Grid 12) := box6980_14_gram74_run32Rows.map Grid.ofRows
private theorem box6980_14_gram74_run32_eq : (box6980_14_gram74_run24.bind (run row6980Orientation.signs 8 0x8673706376535387b286728582658753)) = box6980_14_gram74_run32 := by decide +kernel

private theorem box6980_14_gram74_run : box6980_14_gram32_right.bind (run row6980Orientation.signs 40 0x8673706376535387b28672858265875365218270217053877285706387537653827053877285826570638753765365218270217053877285826570638753765365218270538770638753765353878753) = box6980_14_gram74_run32 :=
  run_from_eq row6980Orientation.signs 8 32 0x8673706376535387b28672858265875365218270217053877285706387537653827053877285826570638753765365218270217053877285826570638753765365218270538770638753765353878753 box6980_14_gram74_run0_eq (run_from_eq row6980Orientation.signs 8 24 0x8673706376535387b286728582658753652182702170538772857063875376538270538772858265706387537653652182702170538772858265706387537653 box6980_14_gram74_run8_eq (run_from_eq row6980Orientation.signs 8 16 0x8673706376535387b2867285826587536521827021705387728570638753765382705387728582657063875376536521 box6980_14_gram74_run16_eq (run_from_eq row6980Orientation.signs 8 8 0x8673706376535387b28672858265875365218270217053877285706387537653 box6980_14_gram74_run24_eq (box6980_14_gram74_run32_eq))))

private def box6980_14_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram74_run32 0 0 3 4 (71396953552772) false).map Grid.toRows)
private def box6980_14_gram74_left : Option (Grid 12) := box6980_14_gram74_leftRows.map Grid.ofRows
private theorem box6980_14_gram74_left_eq : splitChild? row6980Orientation.signs box6980_14_gram74_run32 0 0 3 4 (71396953552772) false = box6980_14_gram74_left := by decide +kernel

private def box6980_14_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram74_run32 0 0 3 4 (71396953552772) true).map Grid.toRows)
private def box6980_14_gram74_right : Option (Grid 12) := box6980_14_gram74_rightRows.map Grid.ofRows
private theorem box6980_14_gram74_right_eq : splitChild? row6980Orientation.signs box6980_14_gram74_run32 0 0 3 4 (71396953552772) true = box6980_14_gram74_right := by decide +kernel

private def box6980_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram74_left.bind (run row6980Orientation.signs 6 0x4210b5867183816364314031))).map Grid.toRows)
private def box6980_14_gram75_run0 : Option (Grid 12) := box6980_14_gram75_run0Rows.map Grid.ofRows
private theorem box6980_14_gram75_run0_eq : (box6980_14_gram74_left.bind (run row6980Orientation.signs 6 0x4210b5867183816364314031)) = box6980_14_gram75_run0 := by decide +kernel

private theorem box6980_14_gram75_run : box6980_14_gram74_left.bind (run row6980Orientation.signs 6 0x4210b5867183816364314031) = box6980_14_gram75_run0 :=
  box6980_14_gram75_run0_eq

private def box6980_14_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram75_run0 0 0 1 5 (-3185650883151) false).map Grid.toRows)
private def box6980_14_gram75_left : Option (Grid 12) := box6980_14_gram75_leftRows.map Grid.ofRows
private theorem box6980_14_gram75_left_eq : splitChild? row6980Orientation.signs box6980_14_gram75_run0 0 0 1 5 (-3185650883151) false = box6980_14_gram75_left := by decide +kernel

private def box6980_14_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram75_run0 0 0 1 5 (-3185650883151) true).map Grid.toRows)
private def box6980_14_gram75_right : Option (Grid 12) := box6980_14_gram75_rightRows.map Grid.ofRows
private theorem box6980_14_gram75_right_eq : splitChild? row6980Orientation.signs box6980_14_gram75_run0 0 0 1 5 (-3185650883151) true = box6980_14_gram75_right := by decide +kernel

private def box6980_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram75_left.bind (run row6980Orientation.signs 6 0xb062b2868270815371537251))).map Grid.toRows)
private def box6980_14_gram76_run0 : Option (Grid 12) := box6980_14_gram76_run0Rows.map Grid.ofRows
private theorem box6980_14_gram76_run0_eq : (box6980_14_gram75_left.bind (run row6980Orientation.signs 6 0xb062b2868270815371537251)) = box6980_14_gram76_run0 := by decide +kernel

private theorem box6980_14_gram76_run : box6980_14_gram75_left.bind (run row6980Orientation.signs 6 0xb062b2868270815371537251) = box6980_14_gram76_run0 :=
  box6980_14_gram76_run0_eq

private def box6980_14_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram76_run0 0 0 3 4 (50087657905741) false).map Grid.toRows)
private def box6980_14_gram76_left : Option (Grid 12) := box6980_14_gram76_leftRows.map Grid.ofRows
private theorem box6980_14_gram76_left_eq : splitChild? row6980Orientation.signs box6980_14_gram76_run0 0 0 3 4 (50087657905741) false = box6980_14_gram76_left := by decide +kernel

private def box6980_14_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram76_run0 0 0 3 4 (50087657905741) true).map Grid.toRows)
private def box6980_14_gram76_right : Option (Grid 12) := box6980_14_gram76_rightRows.map Grid.ofRows
private theorem box6980_14_gram76_right_eq : splitChild? row6980Orientation.signs box6980_14_gram76_run0 0 0 3 4 (50087657905741) true = box6980_14_gram76_right := by decide +kernel

private def box6980_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram76_left.bind (run row6980Orientation.signs 1 0x4031))).map Grid.toRows)
private def box6980_14_gram77_run0 : Option (Grid 12) := box6980_14_gram77_run0Rows.map Grid.ofRows
private theorem box6980_14_gram77_run0_eq : (box6980_14_gram76_left.bind (run row6980Orientation.signs 1 0x4031)) = box6980_14_gram77_run0 := by decide +kernel

private theorem box6980_14_gram77_run : box6980_14_gram76_left.bind (run row6980Orientation.signs 1 0x4031) = box6980_14_gram77_run0 :=
  box6980_14_gram77_run0_eq

private def box6980_14_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram77_run0 0 0 1 5 (-18044132636534) false).map Grid.toRows)
private def box6980_14_gram77_left : Option (Grid 12) := box6980_14_gram77_leftRows.map Grid.ofRows
private theorem box6980_14_gram77_left_eq : splitChild? row6980Orientation.signs box6980_14_gram77_run0 0 0 1 5 (-18044132636534) false = box6980_14_gram77_left := by decide +kernel

private def box6980_14_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram77_run0 0 0 1 5 (-18044132636534) true).map Grid.toRows)
private def box6980_14_gram77_right : Option (Grid 12) := box6980_14_gram77_rightRows.map Grid.ofRows
private theorem box6980_14_gram77_right_eq : splitChild? row6980Orientation.signs box6980_14_gram77_run0 0 0 1 5 (-18044132636534) true = box6980_14_gram77_right := by decide +kernel

private def box6980_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram77_left.bind (run row6980Orientation.signs 8 0x5072725121303210325121707153705260525031))).map Grid.toRows)
private def box6980_14_gram78_run0 : Option (Grid 12) := box6980_14_gram78_run0Rows.map Grid.ofRows
private theorem box6980_14_gram78_run0_eq : (box6980_14_gram77_left.bind (run row6980Orientation.signs 8 0x5072725121303210325121707153705260525031)) = box6980_14_gram78_run0 := by decide +kernel

private def box6980_14_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram78_run0.bind (run row6980Orientation.signs 2 0x50727251))).map Grid.toRows)
private def box6980_14_gram78_run8 : Option (Grid 12) := box6980_14_gram78_run8Rows.map Grid.ofRows
private theorem box6980_14_gram78_run8_eq : (box6980_14_gram78_run0.bind (run row6980Orientation.signs 2 0x50727251)) = box6980_14_gram78_run8 := by decide +kernel

private theorem box6980_14_gram78_run : box6980_14_gram77_left.bind (run row6980Orientation.signs 10 0x5072725121303210325121707153705260525031) = box6980_14_gram78_run8 :=
  run_from_eq row6980Orientation.signs 8 2 0x5072725121303210325121707153705260525031 box6980_14_gram78_run0_eq (box6980_14_gram78_run8_eq)

private def box6980_14_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram78_run8 0 0 3 5 (-67359864208258) false).map Grid.toRows)
private def box6980_14_gram78_left : Option (Grid 12) := box6980_14_gram78_leftRows.map Grid.ofRows
private theorem box6980_14_gram78_left_eq : splitChild? row6980Orientation.signs box6980_14_gram78_run8 0 0 3 5 (-67359864208258) false = box6980_14_gram78_left := by decide +kernel

private def box6980_14_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram78_run8 0 0 3 5 (-67359864208258) true).map Grid.toRows)
private def box6980_14_gram78_right : Option (Grid 12) := box6980_14_gram78_rightRows.map Grid.ofRows
private theorem box6980_14_gram78_right_eq : splitChild? row6980Orientation.signs box6980_14_gram78_run8 0 0 3 5 (-67359864208258) true = box6980_14_gram78_right := by decide +kernel

private def box6980_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram78_left.bind (run row6980Orientation.signs 8 0xb162b286b376765361539381a57165217421827021704230827561539143b562938191439381725132516521a270217061539143b1525471a071725165212170a17486737063875376538153715361536521))).map Grid.toRows)
private def box6980_14_gram79_run0 : Option (Grid 12) := box6980_14_gram79_run0Rows.map Grid.ofRows
private theorem box6980_14_gram79_run0_eq : (box6980_14_gram78_left.bind (run row6980Orientation.signs 8 0xb162b286b376765361539381a57165217421827021704230827561539143b562938191439381725132516521a270217061539143b1525471a071725165212170a17486737063875376538153715361536521)) = box6980_14_gram79_run0 := by decide +kernel

private def box6980_14_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram79_run0.bind (run row6980Orientation.signs 8 0xb162b286b376765361539381a57165217421827021704230827561539143b562938191439381725132516521a270217061539143b1525471a071725165212170a174))).map Grid.toRows)
private def box6980_14_gram79_run8 : Option (Grid 12) := box6980_14_gram79_run8Rows.map Grid.ofRows
private theorem box6980_14_gram79_run8_eq : (box6980_14_gram79_run0.bind (run row6980Orientation.signs 8 0xb162b286b376765361539381a57165217421827021704230827561539143b562938191439381725132516521a270217061539143b1525471a071725165212170a174)) = box6980_14_gram79_run8 := by decide +kernel

private def box6980_14_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram79_run8.bind (run row6980Orientation.signs 8 0xb162b286b376765361539381a57165217421827021704230827561539143b562938191439381725132516521a27021706153))).map Grid.toRows)
private def box6980_14_gram79_run16 : Option (Grid 12) := box6980_14_gram79_run16Rows.map Grid.ofRows
private theorem box6980_14_gram79_run16_eq : (box6980_14_gram79_run8.bind (run row6980Orientation.signs 8 0xb162b286b376765361539381a57165217421827021704230827561539143b562938191439381725132516521a27021706153)) = box6980_14_gram79_run16 := by decide +kernel

private def box6980_14_gram79_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram79_run16.bind (run row6980Orientation.signs 8 0xb162b286b376765361539381a57165217421827021704230827561539143b5629381))).map Grid.toRows)
private def box6980_14_gram79_run24 : Option (Grid 12) := box6980_14_gram79_run24Rows.map Grid.ofRows
private theorem box6980_14_gram79_run24_eq : (box6980_14_gram79_run16.bind (run row6980Orientation.signs 8 0xb162b286b376765361539381a57165217421827021704230827561539143b5629381)) = box6980_14_gram79_run24 := by decide +kernel

private def box6980_14_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram79_run24.bind (run row6980Orientation.signs 8 0xb162b286b376765361539381a57165217421))).map Grid.toRows)
private def box6980_14_gram79_run32 : Option (Grid 12) := box6980_14_gram79_run32Rows.map Grid.ofRows
private theorem box6980_14_gram79_run32_eq : (box6980_14_gram79_run24.bind (run row6980Orientation.signs 8 0xb162b286b376765361539381a57165217421)) = box6980_14_gram79_run32 := by decide +kernel

private def box6980_14_gram79_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram79_run32.bind (run row6980Orientation.signs 1 0xb162))).map Grid.toRows)
private def box6980_14_gram79_run40 : Option (Grid 12) := box6980_14_gram79_run40Rows.map Grid.ofRows
private theorem box6980_14_gram79_run40_eq : (box6980_14_gram79_run32.bind (run row6980Orientation.signs 1 0xb162)) = box6980_14_gram79_run40 := by decide +kernel

private theorem box6980_14_gram79_run : box6980_14_gram78_left.bind (run row6980Orientation.signs 41 0xb162b286b376765361539381a57165217421827021704230827561539143b562938191439381725132516521a270217061539143b1525471a071725165212170a17486737063875376538153715361536521) = box6980_14_gram79_run40 :=
  run_from_eq row6980Orientation.signs 8 33 0xb162b286b376765361539381a57165217421827021704230827561539143b562938191439381725132516521a270217061539143b1525471a071725165212170a17486737063875376538153715361536521 box6980_14_gram79_run0_eq (run_from_eq row6980Orientation.signs 8 25 0xb162b286b376765361539381a57165217421827021704230827561539143b562938191439381725132516521a270217061539143b1525471a071725165212170a174 box6980_14_gram79_run8_eq (run_from_eq row6980Orientation.signs 8 17 0xb162b286b376765361539381a57165217421827021704230827561539143b562938191439381725132516521a27021706153 box6980_14_gram79_run16_eq (run_from_eq row6980Orientation.signs 8 9 0xb162b286b376765361539381a57165217421827021704230827561539143b5629381 box6980_14_gram79_run24_eq (run_from_eq row6980Orientation.signs 8 1 0xb162b286b376765361539381a57165217421 box6980_14_gram79_run32_eq (box6980_14_gram79_run40_eq)))))

private def box6980_14_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram79_run40 0 0 3 4 (39433010082225) false).map Grid.toRows)
private def box6980_14_gram79_left : Option (Grid 12) := box6980_14_gram79_leftRows.map Grid.ofRows
private theorem box6980_14_gram79_left_eq : splitChild? row6980Orientation.signs box6980_14_gram79_run40 0 0 3 4 (39433010082225) false = box6980_14_gram79_left := by decide +kernel

private def box6980_14_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram79_run40 0 0 3 4 (39433010082225) true).map Grid.toRows)
private def box6980_14_gram79_right : Option (Grid 12) := box6980_14_gram79_rightRows.map Grid.ofRows
private theorem box6980_14_gram79_right_eq : splitChild? row6980Orientation.signs box6980_14_gram79_run40 0 0 3 4 (39433010082225) true = box6980_14_gram79_right := by decide +kernel

private def box6980_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram79_left.bind (run row6980Orientation.signs 8 0x21b6b2a4b1949184b462a2718461426164baa2b6b476a17474634263845364baa651b451b432a5716451a2517421542142704230b1a4a174743154314031))).map Grid.toRows)
private def box6980_14_gram80_run0 : Option (Grid 12) := box6980_14_gram80_run0Rows.map Grid.ofRows
private theorem box6980_14_gram80_run0_eq : (box6980_14_gram79_left.bind (run row6980Orientation.signs 8 0x21b6b2a4b1949184b462a2718461426164baa2b6b476a17474634263845364baa651b451b432a5716451a2517421542142704230b1a4a174743154314031)) = box6980_14_gram80_run0 := by decide +kernel

private def box6980_14_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram80_run0.bind (run row6980Orientation.signs 8 0x21b6b2a4b1949184b462a2718461426164baa2b6b476a17474634263845364baa651b451b432a5716451a2517421))).map Grid.toRows)
private def box6980_14_gram80_run8 : Option (Grid 12) := box6980_14_gram80_run8Rows.map Grid.ofRows
private theorem box6980_14_gram80_run8_eq : (box6980_14_gram80_run0.bind (run row6980Orientation.signs 8 0x21b6b2a4b1949184b462a2718461426164baa2b6b476a17474634263845364baa651b451b432a5716451a2517421)) = box6980_14_gram80_run8 := by decide +kernel

private def box6980_14_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram80_run8.bind (run row6980Orientation.signs 8 0x21b6b2a4b1949184b462a2718461426164baa2b6b476a174746342638453))).map Grid.toRows)
private def box6980_14_gram80_run16 : Option (Grid 12) := box6980_14_gram80_run16Rows.map Grid.ofRows
private theorem box6980_14_gram80_run16_eq : (box6980_14_gram80_run8.bind (run row6980Orientation.signs 8 0x21b6b2a4b1949184b462a2718461426164baa2b6b476a174746342638453)) = box6980_14_gram80_run16 := by decide +kernel

private def box6980_14_gram80_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram80_run16.bind (run row6980Orientation.signs 7 0x21b6b2a4b1949184b462a2718461))).map Grid.toRows)
private def box6980_14_gram80_run24 : Option (Grid 12) := box6980_14_gram80_run24Rows.map Grid.ofRows
private theorem box6980_14_gram80_run24_eq : (box6980_14_gram80_run16.bind (run row6980Orientation.signs 7 0x21b6b2a4b1949184b462a2718461)) = box6980_14_gram80_run24 := by decide +kernel

private theorem box6980_14_gram80_run : box6980_14_gram79_left.bind (run row6980Orientation.signs 31 0x21b6b2a4b1949184b462a2718461426164baa2b6b476a17474634263845364baa651b451b432a5716451a2517421542142704230b1a4a174743154314031) = box6980_14_gram80_run24 :=
  run_from_eq row6980Orientation.signs 8 23 0x21b6b2a4b1949184b462a2718461426164baa2b6b476a17474634263845364baa651b451b432a5716451a2517421542142704230b1a4a174743154314031 box6980_14_gram80_run0_eq (run_from_eq row6980Orientation.signs 8 15 0x21b6b2a4b1949184b462a2718461426164baa2b6b476a17474634263845364baa651b451b432a5716451a2517421 box6980_14_gram80_run8_eq (run_from_eq row6980Orientation.signs 8 7 0x21b6b2a4b1949184b462a2718461426164baa2b6b476a174746342638453 box6980_14_gram80_run16_eq (box6980_14_gram80_run24_eq)))

def box6980_14_gram80 : Tree 12 := .close 31 0x21b6b2a4b1949184b462a2718461426164baa2b6b476a17474634263845364baa651b451b432a5716451a2517421542142704230b1a4a174743154314031
private theorem box6980_14_gram80_checked : box6980_14_gram80.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram79_left = true :=
  Tree.checkToFrom_close_eq box6980_14_gram80_run (by decide +kernel)

private def box6980_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram79_right.bind (run row6980Orientation.signs 8 0xb165b5a4b1949174b564a564516454639172b462974264515421423064b94298978596859285967397537453b4616451954184315431403154214230))).map Grid.toRows)
private def box6980_14_gram81_run0 : Option (Grid 12) := box6980_14_gram81_run0Rows.map Grid.ofRows
private theorem box6980_14_gram81_run0_eq : (box6980_14_gram79_right.bind (run row6980Orientation.signs 8 0xb165b5a4b1949174b564a564516454639172b462974264515421423064b94298978596859285967397537453b4616451954184315431403154214230)) = box6980_14_gram81_run0 := by decide +kernel

private def box6980_14_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram81_run0.bind (run row6980Orientation.signs 8 0xb165b5a4b1949174b564a564516454639172b462974264515421423064b94298978596859285967397537453))).map Grid.toRows)
private def box6980_14_gram81_run8 : Option (Grid 12) := box6980_14_gram81_run8Rows.map Grid.ofRows
private theorem box6980_14_gram81_run8_eq : (box6980_14_gram81_run0.bind (run row6980Orientation.signs 8 0xb165b5a4b1949174b564a564516454639172b462974264515421423064b94298978596859285967397537453)) = box6980_14_gram81_run8 := by decide +kernel

private def box6980_14_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram81_run8.bind (run row6980Orientation.signs 8 0xb165b5a4b1949174b564a564516454639172b4629742645154214230))).map Grid.toRows)
private def box6980_14_gram81_run16 : Option (Grid 12) := box6980_14_gram81_run16Rows.map Grid.ofRows
private theorem box6980_14_gram81_run16_eq : (box6980_14_gram81_run8.bind (run row6980Orientation.signs 8 0xb165b5a4b1949174b564a564516454639172b4629742645154214230)) = box6980_14_gram81_run16 := by decide +kernel

private def box6980_14_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram81_run16.bind (run row6980Orientation.signs 6 0xb165b5a4b1949174b564a564))).map Grid.toRows)
private def box6980_14_gram81_run24 : Option (Grid 12) := box6980_14_gram81_run24Rows.map Grid.ofRows
private theorem box6980_14_gram81_run24_eq : (box6980_14_gram81_run16.bind (run row6980Orientation.signs 6 0xb165b5a4b1949174b564a564)) = box6980_14_gram81_run24 := by decide +kernel

private theorem box6980_14_gram81_run : box6980_14_gram79_right.bind (run row6980Orientation.signs 30 0xb165b5a4b1949174b564a564516454639172b462974264515421423064b94298978596859285967397537453b4616451954184315431403154214230) = box6980_14_gram81_run24 :=
  run_from_eq row6980Orientation.signs 8 22 0xb165b5a4b1949174b564a564516454639172b462974264515421423064b94298978596859285967397537453b4616451954184315431403154214230 box6980_14_gram81_run0_eq (run_from_eq row6980Orientation.signs 8 14 0xb165b5a4b1949174b564a564516454639172b462974264515421423064b94298978596859285967397537453 box6980_14_gram81_run8_eq (run_from_eq row6980Orientation.signs 8 6 0xb165b5a4b1949174b564a564516454639172b4629742645154214230 box6980_14_gram81_run16_eq (box6980_14_gram81_run24_eq)))

def box6980_14_gram81 : Tree 12 := .close 30 0xb165b5a4b1949174b564a564516454639172b462974264515421423064b94298978596859285967397537453b4616451954184315431403154214230
private theorem box6980_14_gram81_checked : box6980_14_gram81.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram79_right = true :=
  Tree.checkToFrom_close_eq box6980_14_gram81_run (by decide +kernel)

def box6980_14_gram79 : Tree 12 := .split 41 0xb162b286b376765361539381a57165217421827021704230827561539143b562938191439381725132516521a270217061539143b1525471a071725165212170a17486737063875376538153715361536521 3 4 (39433010082225) box6980_14_gram80 box6980_14_gram81
private theorem box6980_14_gram79_checked : box6980_14_gram79.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram78_left = true :=
  Tree.checkToFrom_split_eq box6980_14_gram79_run box6980_14_gram79_left_eq box6980_14_gram79_right_eq box6980_14_gram80_checked box6980_14_gram81_checked

private def box6980_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram78_right.bind (run row6980Orientation.signs 1 0x3150))).map Grid.toRows)
private def box6980_14_gram82_run0 : Option (Grid 12) := box6980_14_gram82_run0Rows.map Grid.ofRows
private theorem box6980_14_gram82_run0_eq : (box6980_14_gram78_right.bind (run row6980Orientation.signs 1 0x3150)) = box6980_14_gram82_run0 := by decide +kernel

private theorem box6980_14_gram82_run : box6980_14_gram78_right.bind (run row6980Orientation.signs 1 0x3150) = box6980_14_gram82_run0 :=
  box6980_14_gram82_run0_eq

def box6980_14_gram82 : Tree 12 := .close 1 0x3150
private theorem box6980_14_gram82_checked : box6980_14_gram82.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram78_right = true :=
  Tree.checkToFrom_close_eq box6980_14_gram82_run (by decide +kernel)

def box6980_14_gram78 : Tree 12 := .split 10 0x5072725121303210325121707153705260525031 3 5 (-67359864208258) box6980_14_gram79 box6980_14_gram82
private theorem box6980_14_gram78_checked : box6980_14_gram78.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram77_left = true :=
  Tree.checkToFrom_split_eq box6980_14_gram78_run box6980_14_gram78_left_eq box6980_14_gram78_right_eq box6980_14_gram79_checked box6980_14_gram82_checked

private def box6980_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram77_right.bind (run row6980Orientation.signs 8 0x32757153615350727152725121705310b5865072715272512170867387537653715372512170531071535072b15272512170531050727052605272515031))).map Grid.toRows)
private def box6980_14_gram83_run0 : Option (Grid 12) := box6980_14_gram83_run0Rows.map Grid.ofRows
private theorem box6980_14_gram83_run0_eq : (box6980_14_gram77_right.bind (run row6980Orientation.signs 8 0x32757153615350727152725121705310b5865072715272512170867387537653715372512170531071535072b15272512170531050727052605272515031)) = box6980_14_gram83_run0 := by decide +kernel

private def box6980_14_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram83_run0.bind (run row6980Orientation.signs 8 0x32757153615350727152725121705310b5865072715272512170867387537653715372512170531071535072b152))).map Grid.toRows)
private def box6980_14_gram83_run8 : Option (Grid 12) := box6980_14_gram83_run8Rows.map Grid.ofRows
private theorem box6980_14_gram83_run8_eq : (box6980_14_gram83_run0.bind (run row6980Orientation.signs 8 0x32757153615350727152725121705310b5865072715272512170867387537653715372512170531071535072b152)) = box6980_14_gram83_run8 := by decide +kernel

private def box6980_14_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram83_run8.bind (run row6980Orientation.signs 8 0x32757153615350727152725121705310b586507271527251217086738753))).map Grid.toRows)
private def box6980_14_gram83_run16 : Option (Grid 12) := box6980_14_gram83_run16Rows.map Grid.ofRows
private theorem box6980_14_gram83_run16_eq : (box6980_14_gram83_run8.bind (run row6980Orientation.signs 8 0x32757153615350727152725121705310b586507271527251217086738753)) = box6980_14_gram83_run16 := by decide +kernel

private def box6980_14_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram83_run16.bind (run row6980Orientation.signs 7 0x3275715361535072715272512170))).map Grid.toRows)
private def box6980_14_gram83_run24 : Option (Grid 12) := box6980_14_gram83_run24Rows.map Grid.ofRows
private theorem box6980_14_gram83_run24_eq : (box6980_14_gram83_run16.bind (run row6980Orientation.signs 7 0x3275715361535072715272512170)) = box6980_14_gram83_run24 := by decide +kernel

private theorem box6980_14_gram83_run : box6980_14_gram77_right.bind (run row6980Orientation.signs 31 0x32757153615350727152725121705310b5865072715272512170867387537653715372512170531071535072b15272512170531050727052605272515031) = box6980_14_gram83_run24 :=
  run_from_eq row6980Orientation.signs 8 23 0x32757153615350727152725121705310b5865072715272512170867387537653715372512170531071535072b15272512170531050727052605272515031 box6980_14_gram83_run0_eq (run_from_eq row6980Orientation.signs 8 15 0x32757153615350727152725121705310b5865072715272512170867387537653715372512170531071535072b152 box6980_14_gram83_run8_eq (run_from_eq row6980Orientation.signs 8 7 0x32757153615350727152725121705310b586507271527251217086738753 box6980_14_gram83_run16_eq (box6980_14_gram83_run24_eq)))

private def box6980_14_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram83_run24 0 0 3 4 (39433010082225) false).map Grid.toRows)
private def box6980_14_gram83_left : Option (Grid 12) := box6980_14_gram83_leftRows.map Grid.ofRows
private theorem box6980_14_gram83_left_eq : splitChild? row6980Orientation.signs box6980_14_gram83_run24 0 0 3 4 (39433010082225) false = box6980_14_gram83_left := by decide +kernel

private def box6980_14_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram83_run24 0 0 3 4 (39433010082225) true).map Grid.toRows)
private def box6980_14_gram83_right : Option (Grid 12) := box6980_14_gram83_rightRows.map Grid.ofRows
private theorem box6980_14_gram83_right_eq : splitChild? row6980Orientation.signs box6980_14_gram83_run24 0 0 3 4 (39433010082225) true = box6980_14_gram83_right := by decide +kernel

private def box6980_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram83_left.bind (run row6980Orientation.signs 8 0x64baa651b451b432a571b461b35154214270643042303210b586b2863275b165b1a4a1748673765361539143b5627251743154314031652174218270217042305310))).map Grid.toRows)
private def box6980_14_gram84_run0 : Option (Grid 12) := box6980_14_gram84_run0Rows.map Grid.ofRows
private theorem box6980_14_gram84_run0_eq : (box6980_14_gram83_left.bind (run row6980Orientation.signs 8 0x64baa651b451b432a571b461b35154214270643042303210b586b2863275b165b1a4a1748673765361539143b5627251743154314031652174218270217042305310)) = box6980_14_gram84_run0 := by decide +kernel

private def box6980_14_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram84_run0.bind (run row6980Orientation.signs 8 0x64baa651b451b432a571b461b35154214270643042303210b586b2863275b165b1a4a1748673765361539143b56272517431))).map Grid.toRows)
private def box6980_14_gram84_run8 : Option (Grid 12) := box6980_14_gram84_run8Rows.map Grid.ofRows
private theorem box6980_14_gram84_run8_eq : (box6980_14_gram84_run0.bind (run row6980Orientation.signs 8 0x64baa651b451b432a571b461b35154214270643042303210b586b2863275b165b1a4a1748673765361539143b56272517431)) = box6980_14_gram84_run8 := by decide +kernel

private def box6980_14_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram84_run8.bind (run row6980Orientation.signs 8 0x64baa651b451b432a571b461b35154214270643042303210b586b2863275b165b1a4))).map Grid.toRows)
private def box6980_14_gram84_run16 : Option (Grid 12) := box6980_14_gram84_run16Rows.map Grid.ofRows
private theorem box6980_14_gram84_run16_eq : (box6980_14_gram84_run8.bind (run row6980Orientation.signs 8 0x64baa651b451b432a571b461b35154214270643042303210b586b2863275b165b1a4)) = box6980_14_gram84_run16 := by decide +kernel

private def box6980_14_gram84_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram84_run16.bind (run row6980Orientation.signs 8 0x64baa651b451b432a571b461b35154214270))).map Grid.toRows)
private def box6980_14_gram84_run24 : Option (Grid 12) := box6980_14_gram84_run24Rows.map Grid.ofRows
private theorem box6980_14_gram84_run24_eq : (box6980_14_gram84_run16.bind (run row6980Orientation.signs 8 0x64baa651b451b432a571b461b35154214270)) = box6980_14_gram84_run24 := by decide +kernel

private def box6980_14_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram84_run24.bind (run row6980Orientation.signs 1 0x64ba))).map Grid.toRows)
private def box6980_14_gram84_run32 : Option (Grid 12) := box6980_14_gram84_run32Rows.map Grid.ofRows
private theorem box6980_14_gram84_run32_eq : (box6980_14_gram84_run24.bind (run row6980Orientation.signs 1 0x64ba)) = box6980_14_gram84_run32 := by decide +kernel

private theorem box6980_14_gram84_run : box6980_14_gram83_left.bind (run row6980Orientation.signs 33 0x64baa651b451b432a571b461b35154214270643042303210b586b2863275b165b1a4a1748673765361539143b5627251743154314031652174218270217042305310) = box6980_14_gram84_run32 :=
  run_from_eq row6980Orientation.signs 8 25 0x64baa651b451b432a571b461b35154214270643042303210b586b2863275b165b1a4a1748673765361539143b5627251743154314031652174218270217042305310 box6980_14_gram84_run0_eq (run_from_eq row6980Orientation.signs 8 17 0x64baa651b451b432a571b461b35154214270643042303210b586b2863275b165b1a4a1748673765361539143b56272517431 box6980_14_gram84_run8_eq (run_from_eq row6980Orientation.signs 8 9 0x64baa651b451b432a571b461b35154214270643042303210b586b2863275b165b1a4 box6980_14_gram84_run16_eq (run_from_eq row6980Orientation.signs 8 1 0x64baa651b451b432a571b461b35154214270 box6980_14_gram84_run24_eq (box6980_14_gram84_run32_eq))))

private def box6980_14_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram84_run32 0 0 3 5 (-70369616904941) false).map Grid.toRows)
private def box6980_14_gram84_left : Option (Grid 12) := box6980_14_gram84_leftRows.map Grid.ofRows
private theorem box6980_14_gram84_left_eq : splitChild? row6980Orientation.signs box6980_14_gram84_run32 0 0 3 5 (-70369616904941) false = box6980_14_gram84_left := by decide +kernel

private def box6980_14_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram84_run32 0 0 3 5 (-70369616904941) true).map Grid.toRows)
private def box6980_14_gram84_right : Option (Grid 12) := box6980_14_gram84_rightRows.map Grid.ofRows
private theorem box6980_14_gram84_right_eq : splitChild? row6980Orientation.signs box6980_14_gram84_run32 0 0 3 5 (-70369616904941) true = box6980_14_gram84_right := by decide +kernel

private def box6980_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram84_left.bind (run row6980Orientation.signs 8 0x65b1b5212170b165b194b5645463b543b243b4627152b432b25172512170423064bab4763275b365b165b1947653b543b5627152a651725165217421542142702170423064bab4763275b365b5627152a5717251743165217421217064bab786b465a1747183706376538153715361535431))).map Grid.toRows)
private def box6980_14_gram85_run0 : Option (Grid 12) := box6980_14_gram85_run0Rows.map Grid.ofRows
private theorem box6980_14_gram85_run0_eq : (box6980_14_gram84_left.bind (run row6980Orientation.signs 8 0x65b1b5212170b165b194b5645463b543b243b4627152b432b25172512170423064bab4763275b365b165b1947653b543b5627152a651725165217421542142702170423064bab4763275b365b5627152a5717251743165217421217064bab786b465a1747183706376538153715361535431)) = box6980_14_gram85_run0 := by decide +kernel

private def box6980_14_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram85_run0.bind (run row6980Orientation.signs 8 0x65b1b5212170b165b194b5645463b543b243b4627152b432b25172512170423064bab4763275b365b165b1947653b543b5627152a651725165217421542142702170423064bab4763275b365b5627152a5717251743165217421217064bab786b465))).map Grid.toRows)
private def box6980_14_gram85_run8 : Option (Grid 12) := box6980_14_gram85_run8Rows.map Grid.ofRows
private theorem box6980_14_gram85_run8_eq : (box6980_14_gram85_run0.bind (run row6980Orientation.signs 8 0x65b1b5212170b165b194b5645463b543b243b4627152b432b25172512170423064bab4763275b365b165b1947653b543b5627152a651725165217421542142702170423064bab4763275b365b5627152a5717251743165217421217064bab786b465)) = box6980_14_gram85_run8 := by decide +kernel

private def box6980_14_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram85_run8.bind (run row6980Orientation.signs 8 0x65b1b5212170b165b194b5645463b543b243b4627152b432b25172512170423064bab4763275b365b165b1947653b543b5627152a651725165217421542142702170423064bab4763275b365b5627152a571))).map Grid.toRows)
private def box6980_14_gram85_run16 : Option (Grid 12) := box6980_14_gram85_run16Rows.map Grid.ofRows
private theorem box6980_14_gram85_run16_eq : (box6980_14_gram85_run8.bind (run row6980Orientation.signs 8 0x65b1b5212170b165b194b5645463b543b243b4627152b432b25172512170423064bab4763275b365b165b1947653b543b5627152a651725165217421542142702170423064bab4763275b365b5627152a571)) = box6980_14_gram85_run16 := by decide +kernel

private def box6980_14_gram85_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram85_run16.bind (run row6980Orientation.signs 8 0x65b1b5212170b165b194b5645463b543b243b4627152b432b25172512170423064bab4763275b365b165b1947653b543b5627152a651725165217421542142702170))).map Grid.toRows)
private def box6980_14_gram85_run24 : Option (Grid 12) := box6980_14_gram85_run24Rows.map Grid.ofRows
private theorem box6980_14_gram85_run24_eq : (box6980_14_gram85_run16.bind (run row6980Orientation.signs 8 0x65b1b5212170b165b194b5645463b543b243b4627152b432b25172512170423064bab4763275b365b165b1947653b543b5627152a651725165217421542142702170)) = box6980_14_gram85_run24 := by decide +kernel

private def box6980_14_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram85_run24.bind (run row6980Orientation.signs 8 0x65b1b5212170b165b194b5645463b543b243b4627152b432b25172512170423064bab4763275b365b165b1947653b543b562))).map Grid.toRows)
private def box6980_14_gram85_run32 : Option (Grid 12) := box6980_14_gram85_run32Rows.map Grid.ofRows
private theorem box6980_14_gram85_run32_eq : (box6980_14_gram85_run24.bind (run row6980Orientation.signs 8 0x65b1b5212170b165b194b5645463b543b243b4627152b432b25172512170423064bab4763275b365b165b1947653b543b562)) = box6980_14_gram85_run32 := by decide +kernel

private def box6980_14_gram85_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram85_run32.bind (run row6980Orientation.signs 8 0x65b1b5212170b165b194b5645463b543b243b4627152b432b25172512170423064ba))).map Grid.toRows)
private def box6980_14_gram85_run40 : Option (Grid 12) := box6980_14_gram85_run40Rows.map Grid.ofRows
private theorem box6980_14_gram85_run40_eq : (box6980_14_gram85_run32.bind (run row6980Orientation.signs 8 0x65b1b5212170b165b194b5645463b543b243b4627152b432b25172512170423064ba)) = box6980_14_gram85_run40 := by decide +kernel

private def box6980_14_gram85_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram85_run40.bind (run row6980Orientation.signs 8 0x65b1b5212170b165b194b5645463b543b243))).map Grid.toRows)
private def box6980_14_gram85_run48 : Option (Grid 12) := box6980_14_gram85_run48Rows.map Grid.ofRows
private theorem box6980_14_gram85_run48_eq : (box6980_14_gram85_run40.bind (run row6980Orientation.signs 8 0x65b1b5212170b165b194b5645463b543b243)) = box6980_14_gram85_run48 := by decide +kernel

private def box6980_14_gram85_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram85_run48.bind (run row6980Orientation.signs 1 0x65b1))).map Grid.toRows)
private def box6980_14_gram85_run56 : Option (Grid 12) := box6980_14_gram85_run56Rows.map Grid.ofRows
private theorem box6980_14_gram85_run56_eq : (box6980_14_gram85_run48.bind (run row6980Orientation.signs 1 0x65b1)) = box6980_14_gram85_run56 := by decide +kernel

private theorem box6980_14_gram85_run : box6980_14_gram84_left.bind (run row6980Orientation.signs 57 0x65b1b5212170b165b194b5645463b543b243b4627152b432b25172512170423064bab4763275b365b165b1947653b543b5627152a651725165217421542142702170423064bab4763275b365b5627152a5717251743165217421217064bab786b465a1747183706376538153715361535431) = box6980_14_gram85_run56 :=
  run_from_eq row6980Orientation.signs 8 49 0x65b1b5212170b165b194b5645463b543b243b4627152b432b25172512170423064bab4763275b365b165b1947653b543b5627152a651725165217421542142702170423064bab4763275b365b5627152a5717251743165217421217064bab786b465a1747183706376538153715361535431 box6980_14_gram85_run0_eq (run_from_eq row6980Orientation.signs 8 41 0x65b1b5212170b165b194b5645463b543b243b4627152b432b25172512170423064bab4763275b365b165b1947653b543b5627152a651725165217421542142702170423064bab4763275b365b5627152a5717251743165217421217064bab786b465 box6980_14_gram85_run8_eq (run_from_eq row6980Orientation.signs 8 33 0x65b1b5212170b165b194b5645463b543b243b4627152b432b25172512170423064bab4763275b365b165b1947653b543b5627152a651725165217421542142702170423064bab4763275b365b5627152a571 box6980_14_gram85_run16_eq (run_from_eq row6980Orientation.signs 8 25 0x65b1b5212170b165b194b5645463b543b243b4627152b432b25172512170423064bab4763275b365b165b1947653b543b5627152a651725165217421542142702170 box6980_14_gram85_run24_eq (run_from_eq row6980Orientation.signs 8 17 0x65b1b5212170b165b194b5645463b543b243b4627152b432b25172512170423064bab4763275b365b165b1947653b543b562 box6980_14_gram85_run32_eq (run_from_eq row6980Orientation.signs 8 9 0x65b1b5212170b165b194b5645463b543b243b4627152b432b25172512170423064ba box6980_14_gram85_run40_eq (run_from_eq row6980Orientation.signs 8 1 0x65b1b5212170b165b194b5645463b543b243 box6980_14_gram85_run48_eq (box6980_14_gram85_run56_eq)))))))

def box6980_14_gram85 : Tree 12 := .close 57 0x65b1b5212170b165b194b5645463b543b243b4627152b432b25172512170423064bab4763275b365b165b1947653b543b5627152a651725165217421542142702170423064bab4763275b365b5627152a5717251743165217421217064bab786b465a1747183706376538153715361535431
private theorem box6980_14_gram85_checked : box6980_14_gram85.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram84_left = true :=
  Tree.checkToFrom_close_eq box6980_14_gram85_run (by decide +kernel)

private def box6980_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram84_right.bind (run row6980Orientation.signs 1 0x5130))).map Grid.toRows)
private def box6980_14_gram86_run0 : Option (Grid 12) := box6980_14_gram86_run0Rows.map Grid.ofRows
private theorem box6980_14_gram86_run0_eq : (box6980_14_gram84_right.bind (run row6980Orientation.signs 1 0x5130)) = box6980_14_gram86_run0 := by decide +kernel

private theorem box6980_14_gram86_run : box6980_14_gram84_right.bind (run row6980Orientation.signs 1 0x5130) = box6980_14_gram86_run0 :=
  box6980_14_gram86_run0_eq

def box6980_14_gram86 : Tree 12 := .close 1 0x5130
private theorem box6980_14_gram86_checked : box6980_14_gram86.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram84_right = true :=
  Tree.checkToFrom_close_eq box6980_14_gram86_run (by decide +kernel)

def box6980_14_gram84 : Tree 12 := .split 33 0x64baa651b451b432a571b461b35154214270643042303210b586b2863275b165b1a4a1748673765361539143b5627251743154314031652174218270217042305310 3 5 (-70369616904941) box6980_14_gram85 box6980_14_gram86
private theorem box6980_14_gram84_checked : box6980_14_gram84.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram83_left = true :=
  Tree.checkToFrom_split_eq box6980_14_gram84_run box6980_14_gram84_left_eq box6980_14_gram84_right_eq box6980_14_gram85_checked box6980_14_gram86_checked

private def box6980_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram83_right.bind (run row6980Orientation.signs 8 0x654164b99685b465867376539541b4709143b562b06274516451605154314031652154214230))).map Grid.toRows)
private def box6980_14_gram87_run0 : Option (Grid 12) := box6980_14_gram87_run0Rows.map Grid.ofRows
private theorem box6980_14_gram87_run0_eq : (box6980_14_gram83_right.bind (run row6980Orientation.signs 8 0x654164b99685b465867376539541b4709143b562b06274516451605154314031652154214230)) = box6980_14_gram87_run0 := by decide +kernel

private def box6980_14_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram87_run0.bind (run row6980Orientation.signs 8 0x654164b99685b465867376539541b4709143b562b062))).map Grid.toRows)
private def box6980_14_gram87_run8 : Option (Grid 12) := box6980_14_gram87_run8Rows.map Grid.ofRows
private theorem box6980_14_gram87_run8_eq : (box6980_14_gram87_run0.bind (run row6980Orientation.signs 8 0x654164b99685b465867376539541b4709143b562b062)) = box6980_14_gram87_run8 := by decide +kernel

private def box6980_14_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram87_run8.bind (run row6980Orientation.signs 3 0x654164b99685))).map Grid.toRows)
private def box6980_14_gram87_run16 : Option (Grid 12) := box6980_14_gram87_run16Rows.map Grid.ofRows
private theorem box6980_14_gram87_run16_eq : (box6980_14_gram87_run8.bind (run row6980Orientation.signs 3 0x654164b99685)) = box6980_14_gram87_run16 := by decide +kernel

private theorem box6980_14_gram87_run : box6980_14_gram83_right.bind (run row6980Orientation.signs 19 0x654164b99685b465867376539541b4709143b562b06274516451605154314031652154214230) = box6980_14_gram87_run16 :=
  run_from_eq row6980Orientation.signs 8 11 0x654164b99685b465867376539541b4709143b562b06274516451605154314031652154214230 box6980_14_gram87_run0_eq (run_from_eq row6980Orientation.signs 8 3 0x654164b99685b465867376539541b4709143b562b062 box6980_14_gram87_run8_eq (box6980_14_gram87_run16_eq))

def box6980_14_gram87 : Tree 12 := .close 19 0x654164b99685b465867376539541b4709143b562b06274516451605154314031652154214230
private theorem box6980_14_gram87_checked : box6980_14_gram87.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram83_right = true :=
  Tree.checkToFrom_close_eq box6980_14_gram87_run (by decide +kernel)

def box6980_14_gram83 : Tree 12 := .split 31 0x32757153615350727152725121705310b5865072715272512170867387537653715372512170531071535072b15272512170531050727052605272515031 3 4 (39433010082225) box6980_14_gram84 box6980_14_gram87
private theorem box6980_14_gram83_checked : box6980_14_gram83.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram77_right = true :=
  Tree.checkToFrom_split_eq box6980_14_gram83_run box6980_14_gram83_left_eq box6980_14_gram83_right_eq box6980_14_gram84_checked box6980_14_gram87_checked

def box6980_14_gram77 : Tree 12 := .split 1 0x4031 1 5 (-18044132636534) box6980_14_gram78 box6980_14_gram83
private theorem box6980_14_gram77_checked : box6980_14_gram77.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram76_left = true :=
  Tree.checkToFrom_split_eq box6980_14_gram77_run box6980_14_gram77_left_eq box6980_14_gram77_right_eq box6980_14_gram78_checked box6980_14_gram83_checked

private def box6980_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram76_right.bind (run row6980Orientation.signs 8 0x6541652164baa651b470b0a4a574a1747453a071a0415431b470a17474835483547384314031))).map Grid.toRows)
private def box6980_14_gram88_run0 : Option (Grid 12) := box6980_14_gram88_run0Rows.map Grid.ofRows
private theorem box6980_14_gram88_run0_eq : (box6980_14_gram76_right.bind (run row6980Orientation.signs 8 0x6541652164baa651b470b0a4a574a1747453a071a0415431b470a17474835483547384314031)) = box6980_14_gram88_run0 := by decide +kernel

private def box6980_14_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram88_run0.bind (run row6980Orientation.signs 8 0x6541652164baa651b470b0a4a574a1747453a071a041))).map Grid.toRows)
private def box6980_14_gram88_run8 : Option (Grid 12) := box6980_14_gram88_run8Rows.map Grid.ofRows
private theorem box6980_14_gram88_run8_eq : (box6980_14_gram88_run0.bind (run row6980Orientation.signs 8 0x6541652164baa651b470b0a4a574a1747453a071a041)) = box6980_14_gram88_run8 := by decide +kernel

private def box6980_14_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram88_run8.bind (run row6980Orientation.signs 3 0x6541652164ba))).map Grid.toRows)
private def box6980_14_gram88_run16 : Option (Grid 12) := box6980_14_gram88_run16Rows.map Grid.ofRows
private theorem box6980_14_gram88_run16_eq : (box6980_14_gram88_run8.bind (run row6980Orientation.signs 3 0x6541652164ba)) = box6980_14_gram88_run16 := by decide +kernel

private theorem box6980_14_gram88_run : box6980_14_gram76_right.bind (run row6980Orientation.signs 19 0x6541652164baa651b470b0a4a574a1747453a071a0415431b470a17474835483547384314031) = box6980_14_gram88_run16 :=
  run_from_eq row6980Orientation.signs 8 11 0x6541652164baa651b470b0a4a574a1747453a071a0415431b470a17474835483547384314031 box6980_14_gram88_run0_eq (run_from_eq row6980Orientation.signs 8 3 0x6541652164baa651b470b0a4a574a1747453a071a041 box6980_14_gram88_run8_eq (box6980_14_gram88_run16_eq))

def box6980_14_gram88 : Tree 12 := .close 19 0x6541652164baa651b470b0a4a574a1747453a071a0415431b470a17474835483547384314031
private theorem box6980_14_gram88_checked : box6980_14_gram88.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram76_right = true :=
  Tree.checkToFrom_close_eq box6980_14_gram88_run (by decide +kernel)

def box6980_14_gram76 : Tree 12 := .split 6 0xb062b2868270815371537251 3 4 (50087657905741) box6980_14_gram77 box6980_14_gram88
private theorem box6980_14_gram76_checked : box6980_14_gram76.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram75_left = true :=
  Tree.checkToFrom_split_eq box6980_14_gram76_run box6980_14_gram76_left_eq box6980_14_gram76_right_eq box6980_14_gram77_checked box6980_14_gram88_checked

private def box6980_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram75_right.bind (run row6980Orientation.signs 8 0x71522170725171522170715272512170715272512170715272512170715272512170715272512170b162b15271527251217061537152))).map Grid.toRows)
private def box6980_14_gram89_run0 : Option (Grid 12) := box6980_14_gram89_run0Rows.map Grid.ofRows
private theorem box6980_14_gram89_run0_eq : (box6980_14_gram75_right.bind (run row6980Orientation.signs 8 0x71522170725171522170715272512170715272512170715272512170715272512170715272512170b162b15271527251217061537152)) = box6980_14_gram89_run0 := by decide +kernel

private def box6980_14_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram89_run0.bind (run row6980Orientation.signs 8 0x7152217072517152217071527251217071527251217071527251217071527251217071527251))).map Grid.toRows)
private def box6980_14_gram89_run8 : Option (Grid 12) := box6980_14_gram89_run8Rows.map Grid.ofRows
private theorem box6980_14_gram89_run8_eq : (box6980_14_gram89_run0.bind (run row6980Orientation.signs 8 0x7152217072517152217071527251217071527251217071527251217071527251217071527251)) = box6980_14_gram89_run8 := by decide +kernel

private def box6980_14_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram89_run8.bind (run row6980Orientation.signs 8 0x71522170725171522170715272512170715272512170))).map Grid.toRows)
private def box6980_14_gram89_run16 : Option (Grid 12) := box6980_14_gram89_run16Rows.map Grid.ofRows
private theorem box6980_14_gram89_run16_eq : (box6980_14_gram89_run8.bind (run row6980Orientation.signs 8 0x71522170725171522170715272512170715272512170)) = box6980_14_gram89_run16 := by decide +kernel

private def box6980_14_gram89_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram89_run16.bind (run row6980Orientation.signs 3 0x715221707251))).map Grid.toRows)
private def box6980_14_gram89_run24 : Option (Grid 12) := box6980_14_gram89_run24Rows.map Grid.ofRows
private theorem box6980_14_gram89_run24_eq : (box6980_14_gram89_run16.bind (run row6980Orientation.signs 3 0x715221707251)) = box6980_14_gram89_run24 := by decide +kernel

private theorem box6980_14_gram89_run : box6980_14_gram75_right.bind (run row6980Orientation.signs 27 0x71522170725171522170715272512170715272512170715272512170715272512170715272512170b162b15271527251217061537152) = box6980_14_gram89_run24 :=
  run_from_eq row6980Orientation.signs 8 19 0x71522170725171522170715272512170715272512170715272512170715272512170715272512170b162b15271527251217061537152 box6980_14_gram89_run0_eq (run_from_eq row6980Orientation.signs 8 11 0x7152217072517152217071527251217071527251217071527251217071527251217071527251 box6980_14_gram89_run8_eq (run_from_eq row6980Orientation.signs 8 3 0x71522170725171522170715272512170715272512170 box6980_14_gram89_run16_eq (box6980_14_gram89_run24_eq)))

private def box6980_14_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram89_run24 0 0 3 4 (50087657905741) false).map Grid.toRows)
private def box6980_14_gram89_left : Option (Grid 12) := box6980_14_gram89_leftRows.map Grid.ofRows
private theorem box6980_14_gram89_left_eq : splitChild? row6980Orientation.signs box6980_14_gram89_run24 0 0 3 4 (50087657905741) false = box6980_14_gram89_left := by decide +kernel

private def box6980_14_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram89_run24 0 0 3 4 (50087657905741) true).map Grid.toRows)
private def box6980_14_gram89_right : Option (Grid 12) := box6980_14_gram89_rightRows.map Grid.ofRows
private theorem box6980_14_gram89_right_eq : splitChild? row6980Orientation.signs box6980_14_gram89_run24 0 0 3 4 (50087657905741) true = box6980_14_gram89_right := by decide +kernel

private theorem box6980_14_gram90_run : box6980_14_gram89_left.bind (run row6980Orientation.signs 0 0x0) = box6980_14_gram89_left :=
  run_from_zero row6980Orientation.signs 0 box6980_14_gram89_left

private def box6980_14_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram89_left 0 0 1 5 (11672830870231) false).map Grid.toRows)
private def box6980_14_gram90_left : Option (Grid 12) := box6980_14_gram90_leftRows.map Grid.ofRows
private theorem box6980_14_gram90_left_eq : splitChild? row6980Orientation.signs box6980_14_gram89_left 0 0 1 5 (11672830870231) false = box6980_14_gram90_left := by decide +kernel

private def box6980_14_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram89_left 0 0 1 5 (11672830870231) true).map Grid.toRows)
private def box6980_14_gram90_right : Option (Grid 12) := box6980_14_gram90_rightRows.map Grid.ofRows
private theorem box6980_14_gram90_right_eq : splitChild? row6980Orientation.signs box6980_14_gram89_left 0 0 1 5 (11672830870231) true = box6980_14_gram90_right := by decide +kernel

private def box6980_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram90_left.bind (run row6980Orientation.signs 8 0x21755173716376536153715261522170713053105072705272515031))).map Grid.toRows)
private def box6980_14_gram91_run0 : Option (Grid 12) := box6980_14_gram91_run0Rows.map Grid.ofRows
private theorem box6980_14_gram91_run0_eq : (box6980_14_gram90_left.bind (run row6980Orientation.signs 8 0x21755173716376536153715261522170713053105072705272515031)) = box6980_14_gram91_run0 := by decide +kernel

private def box6980_14_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram91_run0.bind (run row6980Orientation.signs 6 0x217551737163765361537152))).map Grid.toRows)
private def box6980_14_gram91_run8 : Option (Grid 12) := box6980_14_gram91_run8Rows.map Grid.ofRows
private theorem box6980_14_gram91_run8_eq : (box6980_14_gram91_run0.bind (run row6980Orientation.signs 6 0x217551737163765361537152)) = box6980_14_gram91_run8 := by decide +kernel

private theorem box6980_14_gram91_run : box6980_14_gram90_left.bind (run row6980Orientation.signs 14 0x21755173716376536153715261522170713053105072705272515031) = box6980_14_gram91_run8 :=
  run_from_eq row6980Orientation.signs 8 6 0x21755173716376536153715261522170713053105072705272515031 box6980_14_gram91_run0_eq (box6980_14_gram91_run8_eq)

def box6980_14_gram91 : Tree 12 := .close 14 0x21755173716376536153715261522170713053105072705272515031
private theorem box6980_14_gram91_checked : box6980_14_gram91.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram90_left = true :=
  Tree.checkToFrom_close_eq box6980_14_gram91_run (by decide +kernel)

private def box6980_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram90_right.bind (run row6980Orientation.signs 4 0x1073715270525031))).map Grid.toRows)
private def box6980_14_gram92_run0 : Option (Grid 12) := box6980_14_gram92_run0Rows.map Grid.ofRows
private theorem box6980_14_gram92_run0_eq : (box6980_14_gram90_right.bind (run row6980Orientation.signs 4 0x1073715270525031)) = box6980_14_gram92_run0 := by decide +kernel

private theorem box6980_14_gram92_run : box6980_14_gram90_right.bind (run row6980Orientation.signs 4 0x1073715270525031) = box6980_14_gram92_run0 :=
  box6980_14_gram92_run0_eq

def box6980_14_gram92 : Tree 12 := .close 4 0x1073715270525031
private theorem box6980_14_gram92_checked : box6980_14_gram92.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram90_right = true :=
  Tree.checkToFrom_close_eq box6980_14_gram92_run (by decide +kernel)

def box6980_14_gram90 : Tree 12 := .split 0 0x0 1 5 (11672830870231) box6980_14_gram91 box6980_14_gram92
private theorem box6980_14_gram90_checked : box6980_14_gram90.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram89_left = true :=
  Tree.checkToFrom_split_eq box6980_14_gram90_run box6980_14_gram90_left_eq box6980_14_gram90_right_eq box6980_14_gram91_checked box6980_14_gram92_checked

private def box6980_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram89_right.bind (run row6980Orientation.signs 8 0x5420429797859285956454637453546164517251652182702170546064ba9685b4657152a651645172516521b4704270217064bab06270526052b571a571a651725160516521b470b286b1a4a174745350435072b0627152a571543182702170a17474835483547371527251843140312170))).map Grid.toRows)
private def box6980_14_gram93_run0 : Option (Grid 12) := box6980_14_gram93_run0Rows.map Grid.ofRows
private theorem box6980_14_gram93_run0_eq : (box6980_14_gram89_right.bind (run row6980Orientation.signs 8 0x5420429797859285956454637453546164517251652182702170546064ba9685b4657152a651645172516521b4704270217064bab06270526052b571a571a651725160516521b470b286b1a4a174745350435072b0627152a571543182702170a17474835483547371527251843140312170)) = box6980_14_gram93_run0 := by decide +kernel

private def box6980_14_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram93_run0.bind (run row6980Orientation.signs 8 0x5420429797859285956454637453546164517251652182702170546064ba9685b4657152a651645172516521b4704270217064bab06270526052b571a571a651725160516521b470b286b1a4a174745350435072b0627152a571543182702170a174))).map Grid.toRows)
private def box6980_14_gram93_run8 : Option (Grid 12) := box6980_14_gram93_run8Rows.map Grid.ofRows
private theorem box6980_14_gram93_run8_eq : (box6980_14_gram93_run0.bind (run row6980Orientation.signs 8 0x5420429797859285956454637453546164517251652182702170546064ba9685b4657152a651645172516521b4704270217064bab06270526052b571a571a651725160516521b470b286b1a4a174745350435072b0627152a571543182702170a174)) = box6980_14_gram93_run8 := by decide +kernel

private def box6980_14_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram93_run8.bind (run row6980Orientation.signs 8 0x5420429797859285956454637453546164517251652182702170546064ba9685b4657152a651645172516521b4704270217064bab06270526052b571a571a651725160516521b470b286b1a4a17474535043))).map Grid.toRows)
private def box6980_14_gram93_run16 : Option (Grid 12) := box6980_14_gram93_run16Rows.map Grid.ofRows
private theorem box6980_14_gram93_run16_eq : (box6980_14_gram93_run8.bind (run row6980Orientation.signs 8 0x5420429797859285956454637453546164517251652182702170546064ba9685b4657152a651645172516521b4704270217064bab06270526052b571a571a651725160516521b470b286b1a4a17474535043)) = box6980_14_gram93_run16 := by decide +kernel

private def box6980_14_gram93_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram93_run16.bind (run row6980Orientation.signs 8 0x5420429797859285956454637453546164517251652182702170546064ba9685b4657152a651645172516521b4704270217064bab06270526052b571a571a6517251))).map Grid.toRows)
private def box6980_14_gram93_run24 : Option (Grid 12) := box6980_14_gram93_run24Rows.map Grid.ofRows
private theorem box6980_14_gram93_run24_eq : (box6980_14_gram93_run16.bind (run row6980Orientation.signs 8 0x5420429797859285956454637453546164517251652182702170546064ba9685b4657152a651645172516521b4704270217064bab06270526052b571a571a6517251)) = box6980_14_gram93_run24 := by decide +kernel

private def box6980_14_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram93_run24.bind (run row6980Orientation.signs 8 0x5420429797859285956454637453546164517251652182702170546064ba9685b4657152a651645172516521b47042702170))).map Grid.toRows)
private def box6980_14_gram93_run32 : Option (Grid 12) := box6980_14_gram93_run32Rows.map Grid.ofRows
private theorem box6980_14_gram93_run32_eq : (box6980_14_gram93_run24.bind (run row6980Orientation.signs 8 0x5420429797859285956454637453546164517251652182702170546064ba9685b4657152a651645172516521b47042702170)) = box6980_14_gram93_run32 := by decide +kernel

private def box6980_14_gram93_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram93_run32.bind (run row6980Orientation.signs 8 0x5420429797859285956454637453546164517251652182702170546064ba9685b465))).map Grid.toRows)
private def box6980_14_gram93_run40 : Option (Grid 12) := box6980_14_gram93_run40Rows.map Grid.ofRows
private theorem box6980_14_gram93_run40_eq : (box6980_14_gram93_run32.bind (run row6980Orientation.signs 8 0x5420429797859285956454637453546164517251652182702170546064ba9685b465)) = box6980_14_gram93_run40 := by decide +kernel

private def box6980_14_gram93_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram93_run40.bind (run row6980Orientation.signs 8 0x542042979785928595645463745354616451))).map Grid.toRows)
private def box6980_14_gram93_run48 : Option (Grid 12) := box6980_14_gram93_run48Rows.map Grid.ofRows
private theorem box6980_14_gram93_run48_eq : (box6980_14_gram93_run40.bind (run row6980Orientation.signs 8 0x542042979785928595645463745354616451)) = box6980_14_gram93_run48 := by decide +kernel

private def box6980_14_gram93_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram93_run48.bind (run row6980Orientation.signs 1 0x5420))).map Grid.toRows)
private def box6980_14_gram93_run56 : Option (Grid 12) := box6980_14_gram93_run56Rows.map Grid.ofRows
private theorem box6980_14_gram93_run56_eq : (box6980_14_gram93_run48.bind (run row6980Orientation.signs 1 0x5420)) = box6980_14_gram93_run56 := by decide +kernel

private theorem box6980_14_gram93_run : box6980_14_gram89_right.bind (run row6980Orientation.signs 57 0x5420429797859285956454637453546164517251652182702170546064ba9685b4657152a651645172516521b4704270217064bab06270526052b571a571a651725160516521b470b286b1a4a174745350435072b0627152a571543182702170a17474835483547371527251843140312170) = box6980_14_gram93_run56 :=
  run_from_eq row6980Orientation.signs 8 49 0x5420429797859285956454637453546164517251652182702170546064ba9685b4657152a651645172516521b4704270217064bab06270526052b571a571a651725160516521b470b286b1a4a174745350435072b0627152a571543182702170a17474835483547371527251843140312170 box6980_14_gram93_run0_eq (run_from_eq row6980Orientation.signs 8 41 0x5420429797859285956454637453546164517251652182702170546064ba9685b4657152a651645172516521b4704270217064bab06270526052b571a571a651725160516521b470b286b1a4a174745350435072b0627152a571543182702170a174 box6980_14_gram93_run8_eq (run_from_eq row6980Orientation.signs 8 33 0x5420429797859285956454637453546164517251652182702170546064ba9685b4657152a651645172516521b4704270217064bab06270526052b571a571a651725160516521b470b286b1a4a17474535043 box6980_14_gram93_run16_eq (run_from_eq row6980Orientation.signs 8 25 0x5420429797859285956454637453546164517251652182702170546064ba9685b4657152a651645172516521b4704270217064bab06270526052b571a571a6517251 box6980_14_gram93_run24_eq (run_from_eq row6980Orientation.signs 8 17 0x5420429797859285956454637453546164517251652182702170546064ba9685b4657152a651645172516521b47042702170 box6980_14_gram93_run32_eq (run_from_eq row6980Orientation.signs 8 9 0x5420429797859285956454637453546164517251652182702170546064ba9685b465 box6980_14_gram93_run40_eq (run_from_eq row6980Orientation.signs 8 1 0x542042979785928595645463745354616451 box6980_14_gram93_run48_eq (box6980_14_gram93_run56_eq)))))))

def box6980_14_gram93 : Tree 12 := .close 57 0x5420429797859285956454637453546164517251652182702170546064ba9685b4657152a651645172516521b4704270217064bab06270526052b571a571a651725160516521b470b286b1a4a174745350435072b0627152a571543182702170a17474835483547371527251843140312170
private theorem box6980_14_gram93_checked : box6980_14_gram93.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram89_right = true :=
  Tree.checkToFrom_close_eq box6980_14_gram93_run (by decide +kernel)

def box6980_14_gram89 : Tree 12 := .split 27 0x71522170725171522170715272512170715272512170715272512170715272512170715272512170b162b15271527251217061537152 3 4 (50087657905741) box6980_14_gram90 box6980_14_gram93
private theorem box6980_14_gram89_checked : box6980_14_gram89.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram75_right = true :=
  Tree.checkToFrom_split_eq box6980_14_gram89_run box6980_14_gram89_left_eq box6980_14_gram89_right_eq box6980_14_gram90_checked box6980_14_gram93_checked

def box6980_14_gram75 : Tree 12 := .split 6 0x4210b5867183816364314031 1 5 (-3185650883151) box6980_14_gram76 box6980_14_gram89
private theorem box6980_14_gram75_checked : box6980_14_gram75.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram74_left = true :=
  Tree.checkToFrom_split_eq box6980_14_gram75_run box6980_14_gram75_left_eq box6980_14_gram75_right_eq box6980_14_gram76_checked box6980_14_gram89_checked

private def box6980_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram74_right.bind (run row6980Orientation.signs 8 0x4053504350724062605264514351403165212170425064ba4298b47692857285827542755374847364735473875374536153a643764395435143704350435072645143518431543140316521b47043708270217072858275748354837183547381636153b0628431643140318270))).map Grid.toRows)
private def box6980_14_gram94_run0 : Option (Grid 12) := box6980_14_gram94_run0Rows.map Grid.ofRows
private theorem box6980_14_gram94_run0_eq : (box6980_14_gram74_right.bind (run row6980Orientation.signs 8 0x4053504350724062605264514351403165212170425064ba4298b47692857285827542755374847364735473875374536153a643764395435143704350435072645143518431543140316521b47043708270217072858275748354837183547381636153b0628431643140318270)) = box6980_14_gram94_run0 := by decide +kernel

private def box6980_14_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram94_run0.bind (run row6980Orientation.signs 8 0x4053504350724062605264514351403165212170425064ba4298b47692857285827542755374847364735473875374536153a643764395435143704350435072645143518431543140316521b47043708270217072858275748354837183))).map Grid.toRows)
private def box6980_14_gram94_run8 : Option (Grid 12) := box6980_14_gram94_run8Rows.map Grid.ofRows
private theorem box6980_14_gram94_run8_eq : (box6980_14_gram94_run0.bind (run row6980Orientation.signs 8 0x4053504350724062605264514351403165212170425064ba4298b47692857285827542755374847364735473875374536153a643764395435143704350435072645143518431543140316521b47043708270217072858275748354837183)) = box6980_14_gram94_run8 := by decide +kernel

private def box6980_14_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram94_run8.bind (run row6980Orientation.signs 8 0x4053504350724062605264514351403165212170425064ba4298b47692857285827542755374847364735473875374536153a643764395435143704350435072645143518431543140316521b470))).map Grid.toRows)
private def box6980_14_gram94_run16 : Option (Grid 12) := box6980_14_gram94_run16Rows.map Grid.ofRows
private theorem box6980_14_gram94_run16_eq : (box6980_14_gram94_run8.bind (run row6980Orientation.signs 8 0x4053504350724062605264514351403165212170425064ba4298b47692857285827542755374847364735473875374536153a643764395435143704350435072645143518431543140316521b470)) = box6980_14_gram94_run16 := by decide +kernel

private def box6980_14_gram94_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram94_run16.bind (run row6980Orientation.signs 8 0x4053504350724062605264514351403165212170425064ba4298b47692857285827542755374847364735473875374536153a64376439543514370435043))).map Grid.toRows)
private def box6980_14_gram94_run24 : Option (Grid 12) := box6980_14_gram94_run24Rows.map Grid.ofRows
private theorem box6980_14_gram94_run24_eq : (box6980_14_gram94_run16.bind (run row6980Orientation.signs 8 0x4053504350724062605264514351403165212170425064ba4298b47692857285827542755374847364735473875374536153a64376439543514370435043)) = box6980_14_gram94_run24 := by decide +kernel

private def box6980_14_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram94_run24.bind (run row6980Orientation.signs 8 0x4053504350724062605264514351403165212170425064ba4298b476928572858275427553748473647354738753))).map Grid.toRows)
private def box6980_14_gram94_run32 : Option (Grid 12) := box6980_14_gram94_run32Rows.map Grid.ofRows
private theorem box6980_14_gram94_run32_eq : (box6980_14_gram94_run24.bind (run row6980Orientation.signs 8 0x4053504350724062605264514351403165212170425064ba4298b476928572858275427553748473647354738753)) = box6980_14_gram94_run32 := by decide +kernel

private def box6980_14_gram94_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram94_run32.bind (run row6980Orientation.signs 8 0x4053504350724062605264514351403165212170425064ba4298b4769285))).map Grid.toRows)
private def box6980_14_gram94_run40 : Option (Grid 12) := box6980_14_gram94_run40Rows.map Grid.ofRows
private theorem box6980_14_gram94_run40_eq : (box6980_14_gram94_run32.bind (run row6980Orientation.signs 8 0x4053504350724062605264514351403165212170425064ba4298b4769285)) = box6980_14_gram94_run40 := by decide +kernel

private def box6980_14_gram94_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram94_run40.bind (run row6980Orientation.signs 7 0x4053504350724062605264514351))).map Grid.toRows)
private def box6980_14_gram94_run48 : Option (Grid 12) := box6980_14_gram94_run48Rows.map Grid.ofRows
private theorem box6980_14_gram94_run48_eq : (box6980_14_gram94_run40.bind (run row6980Orientation.signs 7 0x4053504350724062605264514351)) = box6980_14_gram94_run48 := by decide +kernel

private theorem box6980_14_gram94_run : box6980_14_gram74_right.bind (run row6980Orientation.signs 55 0x4053504350724062605264514351403165212170425064ba4298b47692857285827542755374847364735473875374536153a643764395435143704350435072645143518431543140316521b47043708270217072858275748354837183547381636153b0628431643140318270) = box6980_14_gram94_run48 :=
  run_from_eq row6980Orientation.signs 8 47 0x4053504350724062605264514351403165212170425064ba4298b47692857285827542755374847364735473875374536153a643764395435143704350435072645143518431543140316521b47043708270217072858275748354837183547381636153b0628431643140318270 box6980_14_gram94_run0_eq (run_from_eq row6980Orientation.signs 8 39 0x4053504350724062605264514351403165212170425064ba4298b47692857285827542755374847364735473875374536153a643764395435143704350435072645143518431543140316521b47043708270217072858275748354837183 box6980_14_gram94_run8_eq (run_from_eq row6980Orientation.signs 8 31 0x4053504350724062605264514351403165212170425064ba4298b47692857285827542755374847364735473875374536153a643764395435143704350435072645143518431543140316521b470 box6980_14_gram94_run16_eq (run_from_eq row6980Orientation.signs 8 23 0x4053504350724062605264514351403165212170425064ba4298b47692857285827542755374847364735473875374536153a64376439543514370435043 box6980_14_gram94_run24_eq (run_from_eq row6980Orientation.signs 8 15 0x4053504350724062605264514351403165212170425064ba4298b476928572858275427553748473647354738753 box6980_14_gram94_run32_eq (run_from_eq row6980Orientation.signs 8 7 0x4053504350724062605264514351403165212170425064ba4298b4769285 box6980_14_gram94_run40_eq (box6980_14_gram94_run48_eq))))))

def box6980_14_gram94 : Tree 12 := .close 55 0x4053504350724062605264514351403165212170425064ba4298b47692857285827542755374847364735473875374536153a643764395435143704350435072645143518431543140316521b47043708270217072858275748354837183547381636153b0628431643140318270
private theorem box6980_14_gram94_checked : box6980_14_gram94.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram74_right = true :=
  Tree.checkToFrom_close_eq box6980_14_gram94_run (by decide +kernel)

def box6980_14_gram74 : Tree 12 := .split 40 0x8673706376535387b28672858265875365218270217053877285706387537653827053877285826570638753765365218270217053877285826570638753765365218270538770638753765353878753 3 4 (71396953552772) box6980_14_gram75 box6980_14_gram94
theorem box6980_14_gram74_checked : box6980_14_gram74.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box6980_14_gram74_run box6980_14_gram74_left_eq box6980_14_gram74_right_eq box6980_14_gram75_checked box6980_14_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
