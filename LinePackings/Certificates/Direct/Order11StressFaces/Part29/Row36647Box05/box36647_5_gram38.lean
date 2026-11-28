module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

/-! # Gram checks for row 36647 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram4_right.bind (run row36647Orientation.signs 6 0x21a66194915442a698649564))).map Grid.toRows)
private def box36647_5_gram38_run0 : Option (Grid 11) := box36647_5_gram38_run0Rows.map Grid.ofRows
private theorem box36647_5_gram38_run0_eq : (box36647_5_gram4_right.bind (run row36647Orientation.signs 6 0x21a66194915442a698649564)) = box36647_5_gram38_run0 := by decide +kernel

private theorem box36647_5_gram38_run : box36647_5_gram4_right.bind (run row36647Orientation.signs 6 0x21a66194915442a698649564) = box36647_5_gram38_run0 :=
  box36647_5_gram38_run0_eq

private def box36647_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram38_run0 0 0 5 6 (44321333212881) false).map Grid.toRows)
private def box36647_5_gram38_left : Option (Grid 11) := box36647_5_gram38_leftRows.map Grid.ofRows
private theorem box36647_5_gram38_left_eq : splitChild? row36647Orientation.signs box36647_5_gram38_run0 0 0 5 6 (44321333212881) false = box36647_5_gram38_left := by decide +kernel

private def box36647_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram38_run0 0 0 5 6 (44321333212881) true).map Grid.toRows)
private def box36647_5_gram38_right : Option (Grid 11) := box36647_5_gram38_rightRows.map Grid.ofRows
private theorem box36647_5_gram38_right_eq : splitChild? row36647Orientation.signs box36647_5_gram38_run0 0 0 5 6 (44321333212881) true = box36647_5_gram38_right := by decide +kernel

private def box36647_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram38_left.bind (run row36647Orientation.signs 8 0xa6212150509795647083807380927092907254619041502140752165708365a287928092907290417496928682a5a2657654708365a287927692749280928561405190415021928682a5a2654265a1652165986465a286a18561546140515021a2652165816465a286a186a5a265819461949164915465a261a5a26595648564))).map Grid.toRows)
private def box36647_5_gram39_run0 : Option (Grid 11) := box36647_5_gram39_run0Rows.map Grid.ofRows
private theorem box36647_5_gram39_run0_eq : (box36647_5_gram38_left.bind (run row36647Orientation.signs 8 0xa6212150509795647083807380927092907254619041502140752165708365a287928092907290417496928682a5a2657654708365a287927692749280928561405190415021928682a5a2654265a1652165986465a286a18561546140515021a2652165816465a286a186a5a265819461949164915465a261a5a26595648564)) = box36647_5_gram39_run0 := by decide +kernel

private def box36647_5_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram39_run0.bind (run row36647Orientation.signs 8 0xa6212150509795647083807380927092907254619041502140752165708365a287928092907290417496928682a5a2657654708365a287927692749280928561405190415021928682a5a2654265a1652165986465a286a18561546140515021a2652165816465a286a186a5a2658194))).map Grid.toRows)
private def box36647_5_gram39_run8 : Option (Grid 11) := box36647_5_gram39_run8Rows.map Grid.ofRows
private theorem box36647_5_gram39_run8_eq : (box36647_5_gram39_run0.bind (run row36647Orientation.signs 8 0xa6212150509795647083807380927092907254619041502140752165708365a287928092907290417496928682a5a2657654708365a287927692749280928561405190415021928682a5a2654265a1652165986465a286a18561546140515021a2652165816465a286a186a5a2658194)) = box36647_5_gram39_run8 := by decide +kernel

private def box36647_5_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram39_run8.bind (run row36647Orientation.signs 8 0xa6212150509795647083807380927092907254619041502140752165708365a287928092907290417496928682a5a2657654708365a287927692749280928561405190415021928682a5a2654265a1652165986465a286a18561546140515021))).map Grid.toRows)
private def box36647_5_gram39_run16 : Option (Grid 11) := box36647_5_gram39_run16Rows.map Grid.ofRows
private theorem box36647_5_gram39_run16_eq : (box36647_5_gram39_run8.bind (run row36647Orientation.signs 8 0xa6212150509795647083807380927092907254619041502140752165708365a287928092907290417496928682a5a2657654708365a287927692749280928561405190415021928682a5a2654265a1652165986465a286a18561546140515021)) = box36647_5_gram39_run16 := by decide +kernel

private def box36647_5_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram39_run16.bind (run row36647Orientation.signs 8 0xa6212150509795647083807380927092907254619041502140752165708365a287928092907290417496928682a5a2657654708365a287927692749280928561405190415021928682a5a2654265a165))).map Grid.toRows)
private def box36647_5_gram39_run24 : Option (Grid 11) := box36647_5_gram39_run24Rows.map Grid.ofRows
private theorem box36647_5_gram39_run24_eq : (box36647_5_gram39_run16.bind (run row36647Orientation.signs 8 0xa6212150509795647083807380927092907254619041502140752165708365a287928092907290417496928682a5a2657654708365a287927692749280928561405190415021928682a5a2654265a165)) = box36647_5_gram39_run24 := by decide +kernel

private def box36647_5_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram39_run24.bind (run row36647Orientation.signs 8 0xa6212150509795647083807380927092907254619041502140752165708365a287928092907290417496928682a5a2657654708365a287927692749280928561))).map Grid.toRows)
private def box36647_5_gram39_run32 : Option (Grid 11) := box36647_5_gram39_run32Rows.map Grid.ofRows
private theorem box36647_5_gram39_run32_eq : (box36647_5_gram39_run24.bind (run row36647Orientation.signs 8 0xa6212150509795647083807380927092907254619041502140752165708365a287928092907290417496928682a5a2657654708365a287927692749280928561)) = box36647_5_gram39_run32 := by decide +kernel

private def box36647_5_gram39_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram39_run32.bind (run row36647Orientation.signs 8 0xa6212150509795647083807380927092907254619041502140752165708365a287928092907290417496928682a5a265))).map Grid.toRows)
private def box36647_5_gram39_run40 : Option (Grid 11) := box36647_5_gram39_run40Rows.map Grid.ofRows
private theorem box36647_5_gram39_run40_eq : (box36647_5_gram39_run32.bind (run row36647Orientation.signs 8 0xa6212150509795647083807380927092907254619041502140752165708365a287928092907290417496928682a5a265)) = box36647_5_gram39_run40 := by decide +kernel

private def box36647_5_gram39_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram39_run40.bind (run row36647Orientation.signs 8 0xa6212150509795647083807380927092907254619041502140752165708365a2))).map Grid.toRows)
private def box36647_5_gram39_run48 : Option (Grid 11) := box36647_5_gram39_run48Rows.map Grid.ofRows
private theorem box36647_5_gram39_run48_eq : (box36647_5_gram39_run40.bind (run row36647Orientation.signs 8 0xa6212150509795647083807380927092907254619041502140752165708365a2)) = box36647_5_gram39_run48 := by decide +kernel

private def box36647_5_gram39_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram39_run48.bind (run row36647Orientation.signs 8 0xa6212150509795647083807380927092))).map Grid.toRows)
private def box36647_5_gram39_run56 : Option (Grid 11) := box36647_5_gram39_run56Rows.map Grid.ofRows
private theorem box36647_5_gram39_run56_eq : (box36647_5_gram39_run48.bind (run row36647Orientation.signs 8 0xa6212150509795647083807380927092)) = box36647_5_gram39_run56 := by decide +kernel

private theorem box36647_5_gram39_run : box36647_5_gram38_left.bind (run row36647Orientation.signs 64 0xa6212150509795647083807380927092907254619041502140752165708365a287928092907290417496928682a5a2657654708365a287927692749280928561405190415021928682a5a2654265a1652165986465a286a18561546140515021a2652165816465a286a186a5a265819461949164915465a261a5a26595648564) = box36647_5_gram39_run56 :=
  run_from_eq row36647Orientation.signs 8 56 0xa6212150509795647083807380927092907254619041502140752165708365a287928092907290417496928682a5a2657654708365a287927692749280928561405190415021928682a5a2654265a1652165986465a286a18561546140515021a2652165816465a286a186a5a265819461949164915465a261a5a26595648564 box36647_5_gram39_run0_eq (run_from_eq row36647Orientation.signs 8 48 0xa6212150509795647083807380927092907254619041502140752165708365a287928092907290417496928682a5a2657654708365a287927692749280928561405190415021928682a5a2654265a1652165986465a286a18561546140515021a2652165816465a286a186a5a2658194 box36647_5_gram39_run8_eq (run_from_eq row36647Orientation.signs 8 40 0xa6212150509795647083807380927092907254619041502140752165708365a287928092907290417496928682a5a2657654708365a287927692749280928561405190415021928682a5a2654265a1652165986465a286a18561546140515021 box36647_5_gram39_run16_eq (run_from_eq row36647Orientation.signs 8 32 0xa6212150509795647083807380927092907254619041502140752165708365a287928092907290417496928682a5a2657654708365a287927692749280928561405190415021928682a5a2654265a165 box36647_5_gram39_run24_eq (run_from_eq row36647Orientation.signs 8 24 0xa6212150509795647083807380927092907254619041502140752165708365a287928092907290417496928682a5a2657654708365a287927692749280928561 box36647_5_gram39_run32_eq (run_from_eq row36647Orientation.signs 8 16 0xa6212150509795647083807380927092907254619041502140752165708365a287928092907290417496928682a5a265 box36647_5_gram39_run40_eq (run_from_eq row36647Orientation.signs 8 8 0xa6212150509795647083807380927092907254619041502140752165708365a2 box36647_5_gram39_run48_eq (box36647_5_gram39_run56_eq)))))))

def box36647_5_gram39 : Tree 11 := .close 64 0xa6212150509795647083807380927092907254619041502140752165708365a287928092907290417496928682a5a2657654708365a287927692749280928561405190415021928682a5a2654265a1652165986465a286a18561546140515021a2652165816465a286a186a5a265819461949164915465a261a5a26595648564
private theorem box36647_5_gram39_checked : box36647_5_gram39.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram38_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram39_run (by decide +kernel)

private def box36647_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram38_right.bind (run row36647Orientation.signs 3 0xa26542656152))).map Grid.toRows)
private def box36647_5_gram40_run0 : Option (Grid 11) := box36647_5_gram40_run0Rows.map Grid.ofRows
private theorem box36647_5_gram40_run0_eq : (box36647_5_gram38_right.bind (run row36647Orientation.signs 3 0xa26542656152)) = box36647_5_gram40_run0 := by decide +kernel

private theorem box36647_5_gram40_run : box36647_5_gram38_right.bind (run row36647Orientation.signs 3 0xa26542656152) = box36647_5_gram40_run0 :=
  box36647_5_gram40_run0_eq

private def box36647_5_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram40_run0 0 0 4 5 (18046266511059) false).map Grid.toRows)
private def box36647_5_gram40_left : Option (Grid 11) := box36647_5_gram40_leftRows.map Grid.ofRows
private theorem box36647_5_gram40_left_eq : splitChild? row36647Orientation.signs box36647_5_gram40_run0 0 0 4 5 (18046266511059) false = box36647_5_gram40_left := by decide +kernel

private def box36647_5_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram40_run0 0 0 4 5 (18046266511059) true).map Grid.toRows)
private def box36647_5_gram40_right : Option (Grid 11) := box36647_5_gram40_rightRows.map Grid.ofRows
private theorem box36647_5_gram40_right_eq : splitChild? row36647Orientation.signs box36647_5_gram40_run0 0 0 4 5 (18046266511059) true = box36647_5_gram40_right := by decide +kernel

private def box36647_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram40_left.bind (run row36647Orientation.signs 8 0x86a186a5856486a58194856491649154))).map Grid.toRows)
private def box36647_5_gram41_run0 : Option (Grid 11) := box36647_5_gram41_run0Rows.map Grid.ofRows
private theorem box36647_5_gram41_run0_eq : (box36647_5_gram40_left.bind (run row36647Orientation.signs 8 0x86a186a5856486a58194856491649154)) = box36647_5_gram41_run0 := by decide +kernel

private theorem box36647_5_gram41_run : box36647_5_gram40_left.bind (run row36647Orientation.signs 8 0x86a186a5856486a58194856491649154) = box36647_5_gram41_run0 :=
  box36647_5_gram41_run0_eq

private def box36647_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram41_run0 0 0 4 6 (-120189499548354) false).map Grid.toRows)
private def box36647_5_gram41_left : Option (Grid 11) := box36647_5_gram41_leftRows.map Grid.ofRows
private theorem box36647_5_gram41_left_eq : splitChild? row36647Orientation.signs box36647_5_gram41_run0 0 0 4 6 (-120189499548354) false = box36647_5_gram41_left := by decide +kernel

private def box36647_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram41_run0 0 0 4 6 (-120189499548354) true).map Grid.toRows)
private def box36647_5_gram41_right : Option (Grid 11) := box36647_5_gram41_rightRows.map Grid.ofRows
private theorem box36647_5_gram41_right_eq : splitChild? row36647Orientation.signs box36647_5_gram41_run0 0 0 4 6 (-120189499548354) true = box36647_5_gram41_right := by decide +kernel

private def box36647_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram41_left.bind (run row36647Orientation.signs 7 0x986486a14051502121a661948164))).map Grid.toRows)
private def box36647_5_gram42_run0 : Option (Grid 11) := box36647_5_gram42_run0Rows.map Grid.ofRows
private theorem box36647_5_gram42_run0_eq : (box36647_5_gram41_left.bind (run row36647Orientation.signs 7 0x986486a14051502121a661948164)) = box36647_5_gram42_run0 := by decide +kernel

private theorem box36647_5_gram42_run : box36647_5_gram41_left.bind (run row36647Orientation.signs 7 0x986486a14051502121a661948164) = box36647_5_gram42_run0 :=
  box36647_5_gram42_run0_eq

private def box36647_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram42_run0 0 0 5 6 (69487512250955) false).map Grid.toRows)
private def box36647_5_gram42_left : Option (Grid 11) := box36647_5_gram42_leftRows.map Grid.ofRows
private theorem box36647_5_gram42_left_eq : splitChild? row36647Orientation.signs box36647_5_gram42_run0 0 0 5 6 (69487512250955) false = box36647_5_gram42_left := by decide +kernel

private def box36647_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram42_run0 0 0 5 6 (69487512250955) true).map Grid.toRows)
private def box36647_5_gram42_right : Option (Grid 11) := box36647_5_gram42_rightRows.map Grid.ofRows
private theorem box36647_5_gram42_right_eq : splitChild? row36647Orientation.signs box36647_5_gram42_run0 0 0 5 6 (69487512250955) true = box36647_5_gram42_right := by decide +kernel

private def box36647_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram42_left.bind (run row36647Orientation.signs 8 0x705470838073879280927092907250626052605190418290509774969286986476547083879276927492809286a1405190415021928682a5a2654265216595648564916481646152))).map Grid.toRows)
private def box36647_5_gram43_run0 : Option (Grid 11) := box36647_5_gram43_run0Rows.map Grid.ofRows
private theorem box36647_5_gram43_run0_eq : (box36647_5_gram42_left.bind (run row36647Orientation.signs 8 0x705470838073879280927092907250626052605190418290509774969286986476547083879276927492809286a1405190415021928682a5a2654265216595648564916481646152)) = box36647_5_gram43_run0 := by decide +kernel

private def box36647_5_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram43_run0.bind (run row36647Orientation.signs 8 0x705470838073879280927092907250626052605190418290509774969286986476547083879276927492809286a1405190415021928682a5))).map Grid.toRows)
private def box36647_5_gram43_run8 : Option (Grid 11) := box36647_5_gram43_run8Rows.map Grid.ofRows
private theorem box36647_5_gram43_run8_eq : (box36647_5_gram43_run0.bind (run row36647Orientation.signs 8 0x705470838073879280927092907250626052605190418290509774969286986476547083879276927492809286a1405190415021928682a5)) = box36647_5_gram43_run8 := by decide +kernel

private def box36647_5_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram43_run8.bind (run row36647Orientation.signs 8 0x70547083807387928092709290725062605260519041829050977496928698647654708387927692))).map Grid.toRows)
private def box36647_5_gram43_run16 : Option (Grid 11) := box36647_5_gram43_run16Rows.map Grid.ofRows
private theorem box36647_5_gram43_run16_eq : (box36647_5_gram43_run8.bind (run row36647Orientation.signs 8 0x70547083807387928092709290725062605260519041829050977496928698647654708387927692)) = box36647_5_gram43_run16 := by decide +kernel

private def box36647_5_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram43_run16.bind (run row36647Orientation.signs 8 0x705470838073879280927092907250626052605190418290))).map Grid.toRows)
private def box36647_5_gram43_run24 : Option (Grid 11) := box36647_5_gram43_run24Rows.map Grid.ofRows
private theorem box36647_5_gram43_run24_eq : (box36647_5_gram43_run16.bind (run row36647Orientation.signs 8 0x705470838073879280927092907250626052605190418290)) = box36647_5_gram43_run24 := by decide +kernel

private def box36647_5_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram43_run24.bind (run row36647Orientation.signs 4 0x7054708380738792))).map Grid.toRows)
private def box36647_5_gram43_run32 : Option (Grid 11) := box36647_5_gram43_run32Rows.map Grid.ofRows
private theorem box36647_5_gram43_run32_eq : (box36647_5_gram43_run24.bind (run row36647Orientation.signs 4 0x7054708380738792)) = box36647_5_gram43_run32 := by decide +kernel

private theorem box36647_5_gram43_run : box36647_5_gram42_left.bind (run row36647Orientation.signs 36 0x705470838073879280927092907250626052605190418290509774969286986476547083879276927492809286a1405190415021928682a5a2654265216595648564916481646152) = box36647_5_gram43_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x705470838073879280927092907250626052605190418290509774969286986476547083879276927492809286a1405190415021928682a5a2654265216595648564916481646152 box36647_5_gram43_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x705470838073879280927092907250626052605190418290509774969286986476547083879276927492809286a1405190415021928682a5 box36647_5_gram43_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x70547083807387928092709290725062605260519041829050977496928698647654708387927692 box36647_5_gram43_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x705470838073879280927092907250626052605190418290 box36647_5_gram43_run24_eq (box36647_5_gram43_run32_eq))))

def box36647_5_gram43 : Tree 11 := .close 36 0x705470838073879280927092907250626052605190418290509774969286986476547083879276927492809286a1405190415021928682a5a2654265216595648564916481646152
private theorem box36647_5_gram43_checked : box36647_5_gram43.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram42_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram43_run (by decide +kernel)

private def box36647_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram42_right.bind (run row36647Orientation.signs 8 0x9075507470838073874282909286749570959075708380619570421082a57083879250626052856180615061406190416041928682a5406598648164605286a1856150616041a2654265a1659564916481646152))).map Grid.toRows)
private def box36647_5_gram44_run0 : Option (Grid 11) := box36647_5_gram44_run0Rows.map Grid.ofRows
private theorem box36647_5_gram44_run0_eq : (box36647_5_gram42_right.bind (run row36647Orientation.signs 8 0x9075507470838073874282909286749570959075708380619570421082a57083879250626052856180615061406190416041928682a5406598648164605286a1856150616041a2654265a1659564916481646152)) = box36647_5_gram44_run0 := by decide +kernel

private def box36647_5_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram44_run0.bind (run row36647Orientation.signs 8 0x9075507470838073874282909286749570959075708380619570421082a57083879250626052856180615061406190416041928682a5406598648164605286a185615061))).map Grid.toRows)
private def box36647_5_gram44_run8 : Option (Grid 11) := box36647_5_gram44_run8Rows.map Grid.ofRows
private theorem box36647_5_gram44_run8_eq : (box36647_5_gram44_run0.bind (run row36647Orientation.signs 8 0x9075507470838073874282909286749570959075708380619570421082a57083879250626052856180615061406190416041928682a5406598648164605286a185615061)) = box36647_5_gram44_run8 := by decide +kernel

private def box36647_5_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram44_run8.bind (run row36647Orientation.signs 8 0x9075507470838073874282909286749570959075708380619570421082a570838792506260528561806150614061904160419286))).map Grid.toRows)
private def box36647_5_gram44_run16 : Option (Grid 11) := box36647_5_gram44_run16Rows.map Grid.ofRows
private theorem box36647_5_gram44_run16_eq : (box36647_5_gram44_run8.bind (run row36647Orientation.signs 8 0x9075507470838073874282909286749570959075708380619570421082a570838792506260528561806150614061904160419286)) = box36647_5_gram44_run16 := by decide +kernel

private def box36647_5_gram44_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram44_run16.bind (run row36647Orientation.signs 8 0x9075507470838073874282909286749570959075708380619570421082a5708387925062))).map Grid.toRows)
private def box36647_5_gram44_run24 : Option (Grid 11) := box36647_5_gram44_run24Rows.map Grid.ofRows
private theorem box36647_5_gram44_run24_eq : (box36647_5_gram44_run16.bind (run row36647Orientation.signs 8 0x9075507470838073874282909286749570959075708380619570421082a5708387925062)) = box36647_5_gram44_run24 := by decide +kernel

private def box36647_5_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram44_run24.bind (run row36647Orientation.signs 8 0x9075507470838073874282909286749570959075))).map Grid.toRows)
private def box36647_5_gram44_run32 : Option (Grid 11) := box36647_5_gram44_run32Rows.map Grid.ofRows
private theorem box36647_5_gram44_run32_eq : (box36647_5_gram44_run24.bind (run row36647Orientation.signs 8 0x9075507470838073874282909286749570959075)) = box36647_5_gram44_run32 := by decide +kernel

private def box36647_5_gram44_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram44_run32.bind (run row36647Orientation.signs 2 0x90755074))).map Grid.toRows)
private def box36647_5_gram44_run40 : Option (Grid 11) := box36647_5_gram44_run40Rows.map Grid.ofRows
private theorem box36647_5_gram44_run40_eq : (box36647_5_gram44_run32.bind (run row36647Orientation.signs 2 0x90755074)) = box36647_5_gram44_run40 := by decide +kernel

private theorem box36647_5_gram44_run : box36647_5_gram42_right.bind (run row36647Orientation.signs 42 0x9075507470838073874282909286749570959075708380619570421082a57083879250626052856180615061406190416041928682a5406598648164605286a1856150616041a2654265a1659564916481646152) = box36647_5_gram44_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x9075507470838073874282909286749570959075708380619570421082a57083879250626052856180615061406190416041928682a5406598648164605286a1856150616041a2654265a1659564916481646152 box36647_5_gram44_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x9075507470838073874282909286749570959075708380619570421082a57083879250626052856180615061406190416041928682a5406598648164605286a185615061 box36647_5_gram44_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x9075507470838073874282909286749570959075708380619570421082a570838792506260528561806150614061904160419286 box36647_5_gram44_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x9075507470838073874282909286749570959075708380619570421082a5708387925062 box36647_5_gram44_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x9075507470838073874282909286749570959075 box36647_5_gram44_run32_eq (box36647_5_gram44_run40_eq)))))

def box36647_5_gram44 : Tree 11 := .close 42 0x9075507470838073874282909286749570959075708380619570421082a57083879250626052856180615061406190416041928682a5406598648164605286a1856150616041a2654265a1659564916481646152
private theorem box36647_5_gram44_checked : box36647_5_gram44.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram42_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram44_run (by decide +kernel)

def box36647_5_gram42 : Tree 11 := .split 7 0x986486a14051502121a661948164 5 6 (69487512250955) box36647_5_gram43 box36647_5_gram44
private theorem box36647_5_gram42_checked : box36647_5_gram42.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram41_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram42_run box36647_5_gram42_left_eq box36647_5_gram42_right_eq box36647_5_gram43_checked box36647_5_gram44_checked

private def box36647_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram41_right.bind (run row36647Orientation.signs 8 0x807387928092709290419286986486a14051502121a682a56194856491648164))).map Grid.toRows)
private def box36647_5_gram45_run0 : Option (Grid 11) := box36647_5_gram45_run0Rows.map Grid.ofRows
private theorem box36647_5_gram45_run0_eq : (box36647_5_gram41_right.bind (run row36647Orientation.signs 8 0x807387928092709290419286986486a14051502121a682a56194856491648164)) = box36647_5_gram45_run0 := by decide +kernel

private def box36647_5_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram45_run0.bind (run row36647Orientation.signs 8 0x807387928092709290419286986486a1))).map Grid.toRows)
private def box36647_5_gram45_run8 : Option (Grid 11) := box36647_5_gram45_run8Rows.map Grid.ofRows
private theorem box36647_5_gram45_run8_eq : (box36647_5_gram45_run0.bind (run row36647Orientation.signs 8 0x807387928092709290419286986486a1)) = box36647_5_gram45_run8 := by decide +kernel

private theorem box36647_5_gram45_run : box36647_5_gram41_right.bind (run row36647Orientation.signs 16 0x807387928092709290419286986486a14051502121a682a56194856491648164) = box36647_5_gram45_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x807387928092709290419286986486a14051502121a682a56194856491648164 box36647_5_gram45_run0_eq (box36647_5_gram45_run8_eq)

def box36647_5_gram45 : Tree 11 := .close 16 0x807387928092709290419286986486a14051502121a682a56194856491648164
private theorem box36647_5_gram45_checked : box36647_5_gram45.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram41_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram45_run (by decide +kernel)

def box36647_5_gram41 : Tree 11 := .split 8 0x86a186a5856486a58194856491649154 4 6 (-120189499548354) box36647_5_gram42 box36647_5_gram45
private theorem box36647_5_gram41_checked : box36647_5_gram41.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram40_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram41_run box36647_5_gram41_left_eq box36647_5_gram41_right_eq box36647_5_gram42_checked box36647_5_gram45_checked

private def box36647_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram40_right.bind (run row36647Orientation.signs 8 0x438243724251327082a943a8749682a5a265a9649864856492647654725470547492a4526452654254616451925142514051954165415021a2654265216586a491646154a4625462a4526452615265424251))).map Grid.toRows)
private def box36647_5_gram46_run0 : Option (Grid 11) := box36647_5_gram46_run0Rows.map Grid.ofRows
private theorem box36647_5_gram46_run0_eq : (box36647_5_gram40_right.bind (run row36647Orientation.signs 8 0x438243724251327082a943a8749682a5a265a9649864856492647654725470547492a4526452654254616451925142514051954165415021a2654265216586a491646154a4625462a4526452615265424251)) = box36647_5_gram46_run0 := by decide +kernel

private def box36647_5_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram46_run0.bind (run row36647Orientation.signs 8 0x438243724251327082a943a8749682a5a265a9649864856492647654725470547492a4526452654254616451925142514051954165415021a2654265216586a49164))).map Grid.toRows)
private def box36647_5_gram46_run8 : Option (Grid 11) := box36647_5_gram46_run8Rows.map Grid.ofRows
private theorem box36647_5_gram46_run8_eq : (box36647_5_gram46_run0.bind (run row36647Orientation.signs 8 0x438243724251327082a943a8749682a5a265a9649864856492647654725470547492a4526452654254616451925142514051954165415021a2654265216586a49164)) = box36647_5_gram46_run8 := by decide +kernel

private def box36647_5_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram46_run8.bind (run row36647Orientation.signs 8 0x438243724251327082a943a8749682a5a265a9649864856492647654725470547492a4526452654254616451925142514051))).map Grid.toRows)
private def box36647_5_gram46_run16 : Option (Grid 11) := box36647_5_gram46_run16Rows.map Grid.ofRows
private theorem box36647_5_gram46_run16_eq : (box36647_5_gram46_run8.bind (run row36647Orientation.signs 8 0x438243724251327082a943a8749682a5a265a9649864856492647654725470547492a4526452654254616451925142514051)) = box36647_5_gram46_run16 := by decide +kernel

private def box36647_5_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram46_run16.bind (run row36647Orientation.signs 8 0x438243724251327082a943a8749682a5a265a9649864856492647654725470547492))).map Grid.toRows)
private def box36647_5_gram46_run24 : Option (Grid 11) := box36647_5_gram46_run24Rows.map Grid.ofRows
private theorem box36647_5_gram46_run24_eq : (box36647_5_gram46_run16.bind (run row36647Orientation.signs 8 0x438243724251327082a943a8749682a5a265a9649864856492647654725470547492)) = box36647_5_gram46_run24 := by decide +kernel

private def box36647_5_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram46_run24.bind (run row36647Orientation.signs 8 0x438243724251327082a943a8749682a5a265))).map Grid.toRows)
private def box36647_5_gram46_run32 : Option (Grid 11) := box36647_5_gram46_run32Rows.map Grid.ofRows
private theorem box36647_5_gram46_run32_eq : (box36647_5_gram46_run24.bind (run row36647Orientation.signs 8 0x438243724251327082a943a8749682a5a265)) = box36647_5_gram46_run32 := by decide +kernel

private def box36647_5_gram46_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram46_run32.bind (run row36647Orientation.signs 1 0x4382))).map Grid.toRows)
private def box36647_5_gram46_run40 : Option (Grid 11) := box36647_5_gram46_run40Rows.map Grid.ofRows
private theorem box36647_5_gram46_run40_eq : (box36647_5_gram46_run32.bind (run row36647Orientation.signs 1 0x4382)) = box36647_5_gram46_run40 := by decide +kernel

private theorem box36647_5_gram46_run : box36647_5_gram40_right.bind (run row36647Orientation.signs 41 0x438243724251327082a943a8749682a5a265a9649864856492647654725470547492a4526452654254616451925142514051954165415021a2654265216586a491646154a4625462a4526452615265424251) = box36647_5_gram46_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x438243724251327082a943a8749682a5a265a9649864856492647654725470547492a4526452654254616451925142514051954165415021a2654265216586a491646154a4625462a4526452615265424251 box36647_5_gram46_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x438243724251327082a943a8749682a5a265a9649864856492647654725470547492a4526452654254616451925142514051954165415021a2654265216586a49164 box36647_5_gram46_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x438243724251327082a943a8749682a5a265a9649864856492647654725470547492a4526452654254616451925142514051 box36647_5_gram46_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x438243724251327082a943a8749682a5a265a9649864856492647654725470547492 box36647_5_gram46_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x438243724251327082a943a8749682a5a265 box36647_5_gram46_run32_eq (box36647_5_gram46_run40_eq)))))

def box36647_5_gram46 : Tree 11 := .close 41 0x438243724251327082a943a8749682a5a265a9649864856492647654725470547492a4526452654254616451925142514051954165415021a2654265216586a491646154a4625462a4526452615265424251
private theorem box36647_5_gram46_checked : box36647_5_gram46.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram40_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram46_run (by decide +kernel)

def box36647_5_gram40 : Tree 11 := .split 3 0xa26542656152 4 5 (18046266511059) box36647_5_gram41 box36647_5_gram46
private theorem box36647_5_gram40_checked : box36647_5_gram40.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram38_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram40_run box36647_5_gram40_left_eq box36647_5_gram40_right_eq box36647_5_gram41_checked box36647_5_gram46_checked

def box36647_5_gram38 : Tree 11 := .split 6 0x21a66194915442a698649564 5 6 (44321333212881) box36647_5_gram39 box36647_5_gram40
theorem box36647_5_gram38_checked : box36647_5_gram38.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram38_run box36647_5_gram38_left_eq box36647_5_gram38_right_eq box36647_5_gram39_checked box36647_5_gram40_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
