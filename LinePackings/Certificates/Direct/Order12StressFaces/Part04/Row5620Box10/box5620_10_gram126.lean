module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box10.Bounds

/-! # Gram checks for row 5620 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_10_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram92_right.bind (run row5620Orientation.signs 6 0x93767693a397937676939073))).map Grid.toRows)
private def box5620_10_gram126_run0 : Option (Grid 12) := box5620_10_gram126_run0Rows.map Grid.ofRows
private theorem box5620_10_gram126_run0_eq : (box5620_10_gram92_right.bind (run row5620Orientation.signs 6 0x93767693a397937676939073)) = box5620_10_gram126_run0 := by decide +kernel

private theorem box5620_10_gram126_run : box5620_10_gram92_right.bind (run row5620Orientation.signs 6 0x93767693a397937676939073) = box5620_10_gram126_run0 :=
  box5620_10_gram126_run0_eq

private def box5620_10_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram126_run0 0 0 1 9 (66115196030450) false).map Grid.toRows)
private def box5620_10_gram126_left : Option (Grid 12) := box5620_10_gram126_leftRows.map Grid.ofRows
private theorem box5620_10_gram126_left_eq : splitChild? row5620Orientation.signs box5620_10_gram126_run0 0 0 1 9 (66115196030450) false = box5620_10_gram126_left := by decide +kernel

private def box5620_10_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram126_run0 0 0 1 9 (66115196030450) true).map Grid.toRows)
private def box5620_10_gram126_right : Option (Grid 12) := box5620_10_gram126_rightRows.map Grid.ofRows
private theorem box5620_10_gram126_right_eq : splitChild? row5620Orientation.signs box5620_10_gram126_run0 0 0 1 9 (66115196030450) true = box5620_10_gram126_right := by decide +kernel

private def box5620_10_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram126_left.bind (run row5620Orientation.signs 2 0xa1737196))).map Grid.toRows)
private def box5620_10_gram127_run0 : Option (Grid 12) := box5620_10_gram127_run0Rows.map Grid.ofRows
private theorem box5620_10_gram127_run0_eq : (box5620_10_gram126_left.bind (run row5620Orientation.signs 2 0xa1737196)) = box5620_10_gram127_run0 := by decide +kernel

private theorem box5620_10_gram127_run : box5620_10_gram126_left.bind (run row5620Orientation.signs 2 0xa1737196) = box5620_10_gram127_run0 :=
  box5620_10_gram127_run0_eq

private def box5620_10_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram127_run0 0 0 3 9 (-161249750188815) false).map Grid.toRows)
private def box5620_10_gram127_left : Option (Grid 12) := box5620_10_gram127_leftRows.map Grid.ofRows
private theorem box5620_10_gram127_left_eq : splitChild? row5620Orientation.signs box5620_10_gram127_run0 0 0 3 9 (-161249750188815) false = box5620_10_gram127_left := by decide +kernel

private def box5620_10_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram127_run0 0 0 3 9 (-161249750188815) true).map Grid.toRows)
private def box5620_10_gram127_right : Option (Grid 12) := box5620_10_gram127_rightRows.map Grid.ofRows
private theorem box5620_10_gram127_right_eq : splitChild? row5620Orientation.signs box5620_10_gram127_run0 0 0 3 9 (-161249750188815) true = box5620_10_gram127_right := by decide +kernel

private def box5620_10_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram127_left.bind (run row5620Orientation.signs 8 0x97505092926195a091306130a097609790767093976350627691a09121909130931065a7a6976097907676936093907397639063))).map Grid.toRows)
private def box5620_10_gram128_run0 : Option (Grid 12) := box5620_10_gram128_run0Rows.map Grid.ofRows
private theorem box5620_10_gram128_run0_eq : (box5620_10_gram127_left.bind (run row5620Orientation.signs 8 0x97505092926195a091306130a097609790767093976350627691a09121909130931065a7a6976097907676936093907397639063)) = box5620_10_gram128_run0 := by decide +kernel

private def box5620_10_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram128_run0.bind (run row5620Orientation.signs 8 0x97505092926195a091306130a097609790767093976350627691a09121909130931065a7))).map Grid.toRows)
private def box5620_10_gram128_run8 : Option (Grid 12) := box5620_10_gram128_run8Rows.map Grid.ofRows
private theorem box5620_10_gram128_run8_eq : (box5620_10_gram128_run0.bind (run row5620Orientation.signs 8 0x97505092926195a091306130a097609790767093976350627691a09121909130931065a7)) = box5620_10_gram128_run8 := by decide +kernel

private def box5620_10_gram128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram128_run8.bind (run row5620Orientation.signs 8 0x97505092926195a091306130a097609790767093))).map Grid.toRows)
private def box5620_10_gram128_run16 : Option (Grid 12) := box5620_10_gram128_run16Rows.map Grid.ofRows
private theorem box5620_10_gram128_run16_eq : (box5620_10_gram128_run8.bind (run row5620Orientation.signs 8 0x97505092926195a091306130a097609790767093)) = box5620_10_gram128_run16 := by decide +kernel

private def box5620_10_gram128_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram128_run16.bind (run row5620Orientation.signs 2 0x97505092))).map Grid.toRows)
private def box5620_10_gram128_run24 : Option (Grid 12) := box5620_10_gram128_run24Rows.map Grid.ofRows
private theorem box5620_10_gram128_run24_eq : (box5620_10_gram128_run16.bind (run row5620Orientation.signs 2 0x97505092)) = box5620_10_gram128_run24 := by decide +kernel

private theorem box5620_10_gram128_run : box5620_10_gram127_left.bind (run row5620Orientation.signs 26 0x97505092926195a091306130a097609790767093976350627691a09121909130931065a7a6976097907676936093907397639063) = box5620_10_gram128_run24 :=
  run_from_eq row5620Orientation.signs 8 18 0x97505092926195a091306130a097609790767093976350627691a09121909130931065a7a6976097907676936093907397639063 box5620_10_gram128_run0_eq (run_from_eq row5620Orientation.signs 8 10 0x97505092926195a091306130a097609790767093976350627691a09121909130931065a7 box5620_10_gram128_run8_eq (run_from_eq row5620Orientation.signs 8 2 0x97505092926195a091306130a097609790767093 box5620_10_gram128_run16_eq (box5620_10_gram128_run24_eq)))

def box5620_10_gram128 : Tree 12 := .close 26 0x97505092926195a091306130a097609790767093976350627691a09121909130931065a7a6976097907676936093907397639063
private theorem box5620_10_gram128_checked : box5620_10_gram128.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram127_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram128_run (by decide +kernel)

private def box5620_10_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram127_right.bind (run row5620Orientation.signs 5 0xb3878796839676939063))).map Grid.toRows)
private def box5620_10_gram129_run0 : Option (Grid 12) := box5620_10_gram129_run0Rows.map Grid.ofRows
private theorem box5620_10_gram129_run0_eq : (box5620_10_gram127_right.bind (run row5620Orientation.signs 5 0xb3878796839676939063)) = box5620_10_gram129_run0 := by decide +kernel

private theorem box5620_10_gram129_run : box5620_10_gram127_right.bind (run row5620Orientation.signs 5 0xb3878796839676939063) = box5620_10_gram129_run0 :=
  box5620_10_gram129_run0_eq

private def box5620_10_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram129_run0 0 0 7 9 (-47336463770566) false).map Grid.toRows)
private def box5620_10_gram129_left : Option (Grid 12) := box5620_10_gram129_leftRows.map Grid.ofRows
private theorem box5620_10_gram129_left_eq : splitChild? row5620Orientation.signs box5620_10_gram129_run0 0 0 7 9 (-47336463770566) false = box5620_10_gram129_left := by decide +kernel

private def box5620_10_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram129_run0 0 0 7 9 (-47336463770566) true).map Grid.toRows)
private def box5620_10_gram129_right : Option (Grid 12) := box5620_10_gram129_rightRows.map Grid.ofRows
private theorem box5620_10_gram129_right_eq : splitChild? row5620Orientation.signs box5620_10_gram129_run0 0 0 7 9 (-47336463770566) true = box5620_10_gram129_right := by decide +kernel

private def box5620_10_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram129_left.bind (run row5620Orientation.signs 8 0x87b33210b38787b32190b38787967693))).map Grid.toRows)
private def box5620_10_gram130_run0 : Option (Grid 12) := box5620_10_gram130_run0Rows.map Grid.ofRows
private theorem box5620_10_gram130_run0_eq : (box5620_10_gram129_left.bind (run row5620Orientation.signs 8 0x87b33210b38787b32190b38787967693)) = box5620_10_gram130_run0 := by decide +kernel

private theorem box5620_10_gram130_run : box5620_10_gram129_left.bind (run row5620Orientation.signs 8 0x87b33210b38787b32190b38787967693) = box5620_10_gram130_run0 :=
  box5620_10_gram130_run0_eq

private def box5620_10_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram130_run0 0 0 1 9 (45260457447350) false).map Grid.toRows)
private def box5620_10_gram130_left : Option (Grid 12) := box5620_10_gram130_leftRows.map Grid.ofRows
private theorem box5620_10_gram130_left_eq : splitChild? row5620Orientation.signs box5620_10_gram130_run0 0 0 1 9 (45260457447350) false = box5620_10_gram130_left := by decide +kernel

private def box5620_10_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram130_run0 0 0 1 9 (45260457447350) true).map Grid.toRows)
private def box5620_10_gram130_right : Option (Grid 12) := box5620_10_gram130_rightRows.map Grid.ofRows
private theorem box5620_10_gram130_right_eq : splitChild? row5620Orientation.signs box5620_10_gram130_run0 0 0 1 9 (45260457447350) true = box5620_10_gram130_right := by decide +kernel

private def box5620_10_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram130_left.bind (run row5620Orientation.signs 8 0x72a5a295a29175907290a19795a25062a291976192616031219065a7a697a1976197719690767691))).map Grid.toRows)
private def box5620_10_gram131_run0 : Option (Grid 12) := box5620_10_gram131_run0Rows.map Grid.ofRows
private theorem box5620_10_gram131_run0_eq : (box5620_10_gram130_left.bind (run row5620Orientation.signs 8 0x72a5a295a29175907290a19795a25062a291976192616031219065a7a697a1976197719690767691)) = box5620_10_gram131_run0 := by decide +kernel

private def box5620_10_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram131_run0.bind (run row5620Orientation.signs 8 0x72a5a295a29175907290a19795a25062a291976192616031))).map Grid.toRows)
private def box5620_10_gram131_run8 : Option (Grid 12) := box5620_10_gram131_run8Rows.map Grid.ofRows
private theorem box5620_10_gram131_run8_eq : (box5620_10_gram131_run0.bind (run row5620Orientation.signs 8 0x72a5a295a29175907290a19795a25062a291976192616031)) = box5620_10_gram131_run8 := by decide +kernel

private def box5620_10_gram131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram131_run8.bind (run row5620Orientation.signs 4 0x72a5a295a2917590))).map Grid.toRows)
private def box5620_10_gram131_run16 : Option (Grid 12) := box5620_10_gram131_run16Rows.map Grid.ofRows
private theorem box5620_10_gram131_run16_eq : (box5620_10_gram131_run8.bind (run row5620Orientation.signs 4 0x72a5a295a2917590)) = box5620_10_gram131_run16 := by decide +kernel

private theorem box5620_10_gram131_run : box5620_10_gram130_left.bind (run row5620Orientation.signs 20 0x72a5a295a29175907290a19795a25062a291976192616031219065a7a697a1976197719690767691) = box5620_10_gram131_run16 :=
  run_from_eq row5620Orientation.signs 8 12 0x72a5a295a29175907290a19795a25062a291976192616031219065a7a697a1976197719690767691 box5620_10_gram131_run0_eq (run_from_eq row5620Orientation.signs 8 4 0x72a5a295a29175907290a19795a25062a291976192616031 box5620_10_gram131_run8_eq (box5620_10_gram131_run16_eq))

def box5620_10_gram131 : Tree 12 := .close 20 0x72a5a295a29175907290a19795a25062a291976192616031219065a7a697a1976197719690767691
private theorem box5620_10_gram131_checked : box5620_10_gram131.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram130_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram131_run (by decide +kernel)

private def box5620_10_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram130_right.bind (run row5620Orientation.signs 2 0x43914091))).map Grid.toRows)
private def box5620_10_gram132_run0 : Option (Grid 12) := box5620_10_gram132_run0Rows.map Grid.ofRows
private theorem box5620_10_gram132_run0_eq : (box5620_10_gram130_right.bind (run row5620Orientation.signs 2 0x43914091)) = box5620_10_gram132_run0 := by decide +kernel

private theorem box5620_10_gram132_run : box5620_10_gram130_right.bind (run row5620Orientation.signs 2 0x43914091) = box5620_10_gram132_run0 :=
  box5620_10_gram132_run0_eq

private def box5620_10_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram132_run0 0 0 3 9 (-145092150659730) false).map Grid.toRows)
private def box5620_10_gram132_left : Option (Grid 12) := box5620_10_gram132_leftRows.map Grid.ofRows
private theorem box5620_10_gram132_left_eq : splitChild? row5620Orientation.signs box5620_10_gram132_run0 0 0 3 9 (-145092150659730) false = box5620_10_gram132_left := by decide +kernel

private def box5620_10_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram132_run0 0 0 3 9 (-145092150659730) true).map Grid.toRows)
private def box5620_10_gram132_right : Option (Grid 12) := box5620_10_gram132_rightRows.map Grid.ofRows
private theorem box5620_10_gram132_right_eq : splitChild? row5620Orientation.signs box5620_10_gram132_run0 0 0 3 9 (-145092150659730) true = box5620_10_gram132_right := by decide +kernel

private def box5620_10_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram132_left.bind (run row5620Orientation.signs 8 0x972072b887969286829487b34283b2918291429198414230813042103210b387b98487b3b483b183b973804381628062829140913261219061306097b387879683968194769370939073906398434391))).map Grid.toRows)
private def box5620_10_gram133_run0 : Option (Grid 12) := box5620_10_gram133_run0Rows.map Grid.ofRows
private theorem box5620_10_gram133_run0_eq : (box5620_10_gram132_left.bind (run row5620Orientation.signs 8 0x972072b887969286829487b34283b2918291429198414230813042103210b387b98487b3b483b183b973804381628062829140913261219061306097b387879683968194769370939073906398434391)) = box5620_10_gram133_run0 := by decide +kernel

private def box5620_10_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram133_run0.bind (run row5620Orientation.signs 8 0x972072b887969286829487b34283b2918291429198414230813042103210b387b98487b3b483b183b973804381628062829140913261219061306097b3878796))).map Grid.toRows)
private def box5620_10_gram133_run8 : Option (Grid 12) := box5620_10_gram133_run8Rows.map Grid.ofRows
private theorem box5620_10_gram133_run8_eq : (box5620_10_gram133_run0.bind (run row5620Orientation.signs 8 0x972072b887969286829487b34283b2918291429198414230813042103210b387b98487b3b483b183b973804381628062829140913261219061306097b3878796)) = box5620_10_gram133_run8 := by decide +kernel

private def box5620_10_gram133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram133_run8.bind (run row5620Orientation.signs 8 0x972072b887969286829487b34283b2918291429198414230813042103210b387b98487b3b483b183b973804381628062))).map Grid.toRows)
private def box5620_10_gram133_run16 : Option (Grid 12) := box5620_10_gram133_run16Rows.map Grid.ofRows
private theorem box5620_10_gram133_run16_eq : (box5620_10_gram133_run8.bind (run row5620Orientation.signs 8 0x972072b887969286829487b34283b2918291429198414230813042103210b387b98487b3b483b183b973804381628062)) = box5620_10_gram133_run16 := by decide +kernel

private def box5620_10_gram133_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram133_run16.bind (run row5620Orientation.signs 8 0x972072b887969286829487b34283b2918291429198414230813042103210b387))).map Grid.toRows)
private def box5620_10_gram133_run24 : Option (Grid 12) := box5620_10_gram133_run24Rows.map Grid.ofRows
private theorem box5620_10_gram133_run24_eq : (box5620_10_gram133_run16.bind (run row5620Orientation.signs 8 0x972072b887969286829487b34283b2918291429198414230813042103210b387)) = box5620_10_gram133_run24 := by decide +kernel

private def box5620_10_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram133_run24.bind (run row5620Orientation.signs 8 0x972072b887969286829487b34283b291))).map Grid.toRows)
private def box5620_10_gram133_run32 : Option (Grid 12) := box5620_10_gram133_run32Rows.map Grid.ofRows
private theorem box5620_10_gram133_run32_eq : (box5620_10_gram133_run24.bind (run row5620Orientation.signs 8 0x972072b887969286829487b34283b291)) = box5620_10_gram133_run32 := by decide +kernel

private theorem box5620_10_gram133_run : box5620_10_gram132_left.bind (run row5620Orientation.signs 40 0x972072b887969286829487b34283b2918291429198414230813042103210b387b98487b3b483b183b973804381628062829140913261219061306097b387879683968194769370939073906398434391) = box5620_10_gram133_run32 :=
  run_from_eq row5620Orientation.signs 8 32 0x972072b887969286829487b34283b2918291429198414230813042103210b387b98487b3b483b183b973804381628062829140913261219061306097b387879683968194769370939073906398434391 box5620_10_gram133_run0_eq (run_from_eq row5620Orientation.signs 8 24 0x972072b887969286829487b34283b2918291429198414230813042103210b387b98487b3b483b183b973804381628062829140913261219061306097b3878796 box5620_10_gram133_run8_eq (run_from_eq row5620Orientation.signs 8 16 0x972072b887969286829487b34283b2918291429198414230813042103210b387b98487b3b483b183b973804381628062 box5620_10_gram133_run16_eq (run_from_eq row5620Orientation.signs 8 8 0x972072b887969286829487b34283b2918291429198414230813042103210b387 box5620_10_gram133_run24_eq (box5620_10_gram133_run32_eq))))

def box5620_10_gram133 : Tree 12 := .close 40 0x972072b887969286829487b34283b2918291429198414230813042103210b387b98487b3b483b183b973804381628062829140913261219061306097b387879683968194769370939073906398434391
private theorem box5620_10_gram133_checked : box5620_10_gram133.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram132_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram133_run (by decide +kernel)

private def box5620_10_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram132_right.bind (run row5620Orientation.signs 8 0x972072b887969286829487b342839832b291829142914381984121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b38787968396329692868162983282919841213032969286819487b3b17381629832984121303210b38783968294819481629832429142902190879632967196769382939063))).map Grid.toRows)
private def box5620_10_gram134_run0 : Option (Grid 12) := box5620_10_gram134_run0Rows.map Grid.ofRows
private theorem box5620_10_gram134_run0_eq : (box5620_10_gram132_right.bind (run row5620Orientation.signs 8 0x972072b887969286829487b342839832b291829142914381984121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b38787968396329692868162983282919841213032969286819487b3b17381629832984121303210b38783968294819481629832429142902190879632967196769382939063)) = box5620_10_gram134_run0 := by decide +kernel

private def box5620_10_gram134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram134_run0.bind (run row5620Orientation.signs 8 0x972072b887969286829487b342839832b291829142914381984121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b38787968396329692868162983282919841213032969286819487b3b17381629832984121303210b387839682948194816298324291))).map Grid.toRows)
private def box5620_10_gram134_run8 : Option (Grid 12) := box5620_10_gram134_run8Rows.map Grid.ofRows
private theorem box5620_10_gram134_run8_eq : (box5620_10_gram134_run0.bind (run row5620Orientation.signs 8 0x972072b887969286829487b342839832b291829142914381984121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b38787968396329692868162983282919841213032969286819487b3b17381629832984121303210b387839682948194816298324291)) = box5620_10_gram134_run8 := by decide +kernel

private def box5620_10_gram134_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram134_run8.bind (run row5620Orientation.signs 8 0x972072b887969286829487b342839832b291829142914381984121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b38787968396329692868162983282919841213032969286819487b3b1738162983298412130))).map Grid.toRows)
private def box5620_10_gram134_run16 : Option (Grid 12) := box5620_10_gram134_run16Rows.map Grid.ofRows
private theorem box5620_10_gram134_run16_eq : (box5620_10_gram134_run8.bind (run row5620Orientation.signs 8 0x972072b887969286829487b342839832b291829142914381984121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b38787968396329692868162983282919841213032969286819487b3b1738162983298412130)) = box5620_10_gram134_run16 := by decide +kernel

private def box5620_10_gram134_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram134_run16.bind (run row5620Orientation.signs 8 0x972072b887969286829487b342839832b291829142914381984121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b3878796839632969286816298328291984121303296))).map Grid.toRows)
private def box5620_10_gram134_run24 : Option (Grid 12) := box5620_10_gram134_run24Rows.map Grid.ofRows
private theorem box5620_10_gram134_run24_eq : (box5620_10_gram134_run16.bind (run row5620Orientation.signs 8 0x972072b887969286829487b342839832b291829142914381984121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b3878796839632969286816298328291984121303296)) = box5620_10_gram134_run24 := by decide +kernel

private def box5620_10_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram134_run24.bind (run row5620Orientation.signs 8 0x972072b887969286829487b342839832b291829142914381984121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b38787968396))).map Grid.toRows)
private def box5620_10_gram134_run32 : Option (Grid 12) := box5620_10_gram134_run32Rows.map Grid.ofRows
private theorem box5620_10_gram134_run32_eq : (box5620_10_gram134_run24.bind (run row5620Orientation.signs 8 0x972072b887969286829487b342839832b291829142914381984121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b38787968396)) = box5620_10_gram134_run32 := by decide +kernel

private def box5620_10_gram134_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram134_run32.bind (run row5620Orientation.signs 8 0x972072b887969286829487b342839832b291829142914381984121303210b38787968396329692868194b98487b3b483b183b9738162))).map Grid.toRows)
private def box5620_10_gram134_run40 : Option (Grid 12) := box5620_10_gram134_run40Rows.map Grid.ofRows
private theorem box5620_10_gram134_run40_eq : (box5620_10_gram134_run32.bind (run row5620Orientation.signs 8 0x972072b887969286829487b342839832b291829142914381984121303210b38787968396329692868194b98487b3b483b183b9738162)) = box5620_10_gram134_run40 := by decide +kernel

private def box5620_10_gram134_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram134_run40.bind (run row5620Orientation.signs 8 0x972072b887969286829487b342839832b291829142914381984121303210b387879683963296))).map Grid.toRows)
private def box5620_10_gram134_run48 : Option (Grid 12) := box5620_10_gram134_run48Rows.map Grid.ofRows
private theorem box5620_10_gram134_run48_eq : (box5620_10_gram134_run40.bind (run row5620Orientation.signs 8 0x972072b887969286829487b342839832b291829142914381984121303210b387879683963296)) = box5620_10_gram134_run48 := by decide +kernel

private def box5620_10_gram134_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram134_run48.bind (run row5620Orientation.signs 8 0x972072b887969286829487b342839832b29182914291))).map Grid.toRows)
private def box5620_10_gram134_run56 : Option (Grid 12) := box5620_10_gram134_run56Rows.map Grid.ofRows
private theorem box5620_10_gram134_run56_eq : (box5620_10_gram134_run48.bind (run row5620Orientation.signs 8 0x972072b887969286829487b342839832b29182914291)) = box5620_10_gram134_run56 := by decide +kernel

private def box5620_10_gram134_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram134_run56.bind (run row5620Orientation.signs 3 0x972072b88796))).map Grid.toRows)
private def box5620_10_gram134_run64 : Option (Grid 12) := box5620_10_gram134_run64Rows.map Grid.ofRows
private theorem box5620_10_gram134_run64_eq : (box5620_10_gram134_run56.bind (run row5620Orientation.signs 3 0x972072b88796)) = box5620_10_gram134_run64 := by decide +kernel

private theorem box5620_10_gram134_run : box5620_10_gram132_right.bind (run row5620Orientation.signs 67 0x972072b887969286829487b342839832b291829142914381984121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b38787968396329692868162983282919841213032969286819487b3b17381629832984121303210b38783968294819481629832429142902190879632967196769382939063) = box5620_10_gram134_run64 :=
  run_from_eq row5620Orientation.signs 8 59 0x972072b887969286829487b342839832b291829142914381984121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b38787968396329692868162983282919841213032969286819487b3b17381629832984121303210b38783968294819481629832429142902190879632967196769382939063 box5620_10_gram134_run0_eq (run_from_eq row5620Orientation.signs 8 51 0x972072b887969286829487b342839832b291829142914381984121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b38787968396329692868162983282919841213032969286819487b3b17381629832984121303210b387839682948194816298324291 box5620_10_gram134_run8_eq (run_from_eq row5620Orientation.signs 8 43 0x972072b887969286829487b342839832b291829142914381984121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b38787968396329692868162983282919841213032969286819487b3b1738162983298412130 box5620_10_gram134_run16_eq (run_from_eq row5620Orientation.signs 8 35 0x972072b887969286829487b342839832b291829142914381984121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b3878796839632969286816298328291984121303296 box5620_10_gram134_run24_eq (run_from_eq row5620Orientation.signs 8 27 0x972072b887969286829487b342839832b291829142914381984121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b38787968396 box5620_10_gram134_run32_eq (run_from_eq row5620Orientation.signs 8 19 0x972072b887969286829487b342839832b291829142914381984121303210b38787968396329692868194b98487b3b483b183b9738162 box5620_10_gram134_run40_eq (run_from_eq row5620Orientation.signs 8 11 0x972072b887969286829487b342839832b291829142914381984121303210b387879683963296 box5620_10_gram134_run48_eq (run_from_eq row5620Orientation.signs 8 3 0x972072b887969286829487b342839832b29182914291 box5620_10_gram134_run56_eq (box5620_10_gram134_run64_eq))))))))

def box5620_10_gram134 : Tree 12 := .close 67 0x972072b887969286829487b342839832b291829142914381984121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b38787968396329692868162983282919841213032969286819487b3b17381629832984121303210b38783968294819481629832429142902190879632967196769382939063
private theorem box5620_10_gram134_checked : box5620_10_gram134.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram132_right = true :=
  Tree.checkToFrom_close_eq box5620_10_gram134_run (by decide +kernel)

def box5620_10_gram132 : Tree 12 := .split 2 0x43914091 3 9 (-145092150659730) box5620_10_gram133 box5620_10_gram134
private theorem box5620_10_gram132_checked : box5620_10_gram132.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram130_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram132_run box5620_10_gram132_left_eq box5620_10_gram132_right_eq box5620_10_gram133_checked box5620_10_gram134_checked

def box5620_10_gram130 : Tree 12 := .split 8 0x87b33210b38787b32190b38787967693 1 9 (45260457447350) box5620_10_gram131 box5620_10_gram132
private theorem box5620_10_gram130_checked : box5620_10_gram130.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram129_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram130_run box5620_10_gram130_left_eq box5620_10_gram130_right_eq box5620_10_gram131_checked box5620_10_gram132_checked

private def box5620_10_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram129_right.bind (run row5620Orientation.signs 8 0x72b882b7b297827672a5b294b984b483b473b97274914391a2914291a26198417590749042902190b38771969276917672a5819487b3a173816250624091a26172902190952074b883b765a7a697a397a1976197b387879671969276827691769076b97390736073716376917290))).map Grid.toRows)
private def box5620_10_gram135_run0 : Option (Grid 12) := box5620_10_gram135_run0Rows.map Grid.ofRows
private theorem box5620_10_gram135_run0_eq : (box5620_10_gram129_right.bind (run row5620Orientation.signs 8 0x72b882b7b297827672a5b294b984b483b473b97274914391a2914291a26198417590749042902190b38771969276917672a5819487b3a173816250624091a26172902190952074b883b765a7a697a397a1976197b387879671969276827691769076b97390736073716376917290)) = box5620_10_gram135_run0 := by decide +kernel

private def box5620_10_gram135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram135_run0.bind (run row5620Orientation.signs 8 0x72b882b7b297827672a5b294b984b483b473b97274914391a2914291a26198417590749042902190b38771969276917672a5819487b3a173816250624091a26172902190952074b883b765a7a697a397a1976197b3878796719692768276))).map Grid.toRows)
private def box5620_10_gram135_run8 : Option (Grid 12) := box5620_10_gram135_run8Rows.map Grid.ofRows
private theorem box5620_10_gram135_run8_eq : (box5620_10_gram135_run0.bind (run row5620Orientation.signs 8 0x72b882b7b297827672a5b294b984b483b473b97274914391a2914291a26198417590749042902190b38771969276917672a5819487b3a173816250624091a26172902190952074b883b765a7a697a397a1976197b3878796719692768276)) = box5620_10_gram135_run8 := by decide +kernel

private def box5620_10_gram135_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram135_run8.bind (run row5620Orientation.signs 8 0x72b882b7b297827672a5b294b984b483b473b97274914391a2914291a26198417590749042902190b38771969276917672a5819487b3a173816250624091a26172902190952074b883b765a7a697))).map Grid.toRows)
private def box5620_10_gram135_run16 : Option (Grid 12) := box5620_10_gram135_run16Rows.map Grid.ofRows
private theorem box5620_10_gram135_run16_eq : (box5620_10_gram135_run8.bind (run row5620Orientation.signs 8 0x72b882b7b297827672a5b294b984b483b473b97274914391a2914291a26198417590749042902190b38771969276917672a5819487b3a173816250624091a26172902190952074b883b765a7a697)) = box5620_10_gram135_run16 := by decide +kernel

private def box5620_10_gram135_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram135_run16.bind (run row5620Orientation.signs 8 0x72b882b7b297827672a5b294b984b483b473b97274914391a2914291a26198417590749042902190b38771969276917672a5819487b3a173816250624091))).map Grid.toRows)
private def box5620_10_gram135_run24 : Option (Grid 12) := box5620_10_gram135_run24Rows.map Grid.ofRows
private theorem box5620_10_gram135_run24_eq : (box5620_10_gram135_run16.bind (run row5620Orientation.signs 8 0x72b882b7b297827672a5b294b984b483b473b97274914391a2914291a26198417590749042902190b38771969276917672a5819487b3a173816250624091)) = box5620_10_gram135_run24 := by decide +kernel

private def box5620_10_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram135_run24.bind (run row5620Orientation.signs 8 0x72b882b7b297827672a5b294b984b483b473b97274914391a2914291a26198417590749042902190b38771969276))).map Grid.toRows)
private def box5620_10_gram135_run32 : Option (Grid 12) := box5620_10_gram135_run32Rows.map Grid.ofRows
private theorem box5620_10_gram135_run32_eq : (box5620_10_gram135_run24.bind (run row5620Orientation.signs 8 0x72b882b7b297827672a5b294b984b483b473b97274914391a2914291a26198417590749042902190b38771969276)) = box5620_10_gram135_run32 := by decide +kernel

private def box5620_10_gram135_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram135_run32.bind (run row5620Orientation.signs 8 0x72b882b7b297827672a5b294b984b483b473b97274914391a2914291a261))).map Grid.toRows)
private def box5620_10_gram135_run40 : Option (Grid 12) := box5620_10_gram135_run40Rows.map Grid.ofRows
private theorem box5620_10_gram135_run40_eq : (box5620_10_gram135_run32.bind (run row5620Orientation.signs 8 0x72b882b7b297827672a5b294b984b483b473b97274914391a2914291a261)) = box5620_10_gram135_run40 := by decide +kernel

private def box5620_10_gram135_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram135_run40.bind (run row5620Orientation.signs 7 0x72b882b7b297827672a5b294b984))).map Grid.toRows)
private def box5620_10_gram135_run48 : Option (Grid 12) := box5620_10_gram135_run48Rows.map Grid.ofRows
private theorem box5620_10_gram135_run48_eq : (box5620_10_gram135_run40.bind (run row5620Orientation.signs 7 0x72b882b7b297827672a5b294b984)) = box5620_10_gram135_run48 := by decide +kernel

private theorem box5620_10_gram135_run : box5620_10_gram129_right.bind (run row5620Orientation.signs 55 0x72b882b7b297827672a5b294b984b483b473b97274914391a2914291a26198417590749042902190b38771969276917672a5819487b3a173816250624091a26172902190952074b883b765a7a697a397a1976197b387879671969276827691769076b97390736073716376917290) = box5620_10_gram135_run48 :=
  run_from_eq row5620Orientation.signs 8 47 0x72b882b7b297827672a5b294b984b483b473b97274914391a2914291a26198417590749042902190b38771969276917672a5819487b3a173816250624091a26172902190952074b883b765a7a697a397a1976197b387879671969276827691769076b97390736073716376917290 box5620_10_gram135_run0_eq (run_from_eq row5620Orientation.signs 8 39 0x72b882b7b297827672a5b294b984b483b473b97274914391a2914291a26198417590749042902190b38771969276917672a5819487b3a173816250624091a26172902190952074b883b765a7a697a397a1976197b3878796719692768276 box5620_10_gram135_run8_eq (run_from_eq row5620Orientation.signs 8 31 0x72b882b7b297827672a5b294b984b483b473b97274914391a2914291a26198417590749042902190b38771969276917672a5819487b3a173816250624091a26172902190952074b883b765a7a697 box5620_10_gram135_run16_eq (run_from_eq row5620Orientation.signs 8 23 0x72b882b7b297827672a5b294b984b483b473b97274914391a2914291a26198417590749042902190b38771969276917672a5819487b3a173816250624091 box5620_10_gram135_run24_eq (run_from_eq row5620Orientation.signs 8 15 0x72b882b7b297827672a5b294b984b483b473b97274914391a2914291a26198417590749042902190b38771969276 box5620_10_gram135_run32_eq (run_from_eq row5620Orientation.signs 8 7 0x72b882b7b297827672a5b294b984b483b473b97274914391a2914291a261 box5620_10_gram135_run40_eq (box5620_10_gram135_run48_eq))))))

def box5620_10_gram135 : Tree 12 := .close 55 0x72b882b7b297827672a5b294b984b483b473b97274914391a2914291a26198417590749042902190b38771969276917672a5819487b3a173816250624091a26172902190952074b883b765a7a697a397a1976197b387879671969276827691769076b97390736073716376917290
private theorem box5620_10_gram135_checked : box5620_10_gram135.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram129_right = true :=
  Tree.checkToFrom_close_eq box5620_10_gram135_run (by decide +kernel)

def box5620_10_gram129 : Tree 12 := .split 5 0xb3878796839676939063 7 9 (-47336463770566) box5620_10_gram130 box5620_10_gram135
private theorem box5620_10_gram129_checked : box5620_10_gram129.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram127_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram129_run box5620_10_gram129_left_eq box5620_10_gram129_right_eq box5620_10_gram130_checked box5620_10_gram135_checked

def box5620_10_gram127 : Tree 12 := .split 2 0xa1737196 3 9 (-161249750188815) box5620_10_gram128 box5620_10_gram129
private theorem box5620_10_gram127_checked : box5620_10_gram127.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram126_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram127_run box5620_10_gram127_left_eq box5620_10_gram127_right_eq box5620_10_gram128_checked box5620_10_gram129_checked

private def box5620_10_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram126_right.bind (run row5620Orientation.signs 8 0x321032969286218681949384438182619841982181302130321083969286218680628291984180318130806282918031839681949321))).map Grid.toRows)
private def box5620_10_gram136_run0 : Option (Grid 12) := box5620_10_gram136_run0Rows.map Grid.ofRows
private theorem box5620_10_gram136_run0_eq : (box5620_10_gram126_right.bind (run row5620Orientation.signs 8 0x321032969286218681949384438182619841982181302130321083969286218680628291984180318130806282918031839681949321)) = box5620_10_gram136_run0 := by decide +kernel

private def box5620_10_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram136_run0.bind (run row5620Orientation.signs 8 0x3210329692862186819493844381826198419821813021303210839692862186806282919841))).map Grid.toRows)
private def box5620_10_gram136_run8 : Option (Grid 12) := box5620_10_gram136_run8Rows.map Grid.ofRows
private theorem box5620_10_gram136_run8_eq : (box5620_10_gram136_run0.bind (run row5620Orientation.signs 8 0x3210329692862186819493844381826198419821813021303210839692862186806282919841)) = box5620_10_gram136_run8 := by decide +kernel

private def box5620_10_gram136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram136_run8.bind (run row5620Orientation.signs 8 0x32103296928621868194938443818261984198218130))).map Grid.toRows)
private def box5620_10_gram136_run16 : Option (Grid 12) := box5620_10_gram136_run16Rows.map Grid.ofRows
private theorem box5620_10_gram136_run16_eq : (box5620_10_gram136_run8.bind (run row5620Orientation.signs 8 0x32103296928621868194938443818261984198218130)) = box5620_10_gram136_run16 := by decide +kernel

private def box5620_10_gram136_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram136_run16.bind (run row5620Orientation.signs 3 0x321032969286))).map Grid.toRows)
private def box5620_10_gram136_run24 : Option (Grid 12) := box5620_10_gram136_run24Rows.map Grid.ofRows
private theorem box5620_10_gram136_run24_eq : (box5620_10_gram136_run16.bind (run row5620Orientation.signs 3 0x321032969286)) = box5620_10_gram136_run24 := by decide +kernel

private theorem box5620_10_gram136_run : box5620_10_gram126_right.bind (run row5620Orientation.signs 27 0x321032969286218681949384438182619841982181302130321083969286218680628291984180318130806282918031839681949321) = box5620_10_gram136_run24 :=
  run_from_eq row5620Orientation.signs 8 19 0x321032969286218681949384438182619841982181302130321083969286218680628291984180318130806282918031839681949321 box5620_10_gram136_run0_eq (run_from_eq row5620Orientation.signs 8 11 0x3210329692862186819493844381826198419821813021303210839692862186806282919841 box5620_10_gram136_run8_eq (run_from_eq row5620Orientation.signs 8 3 0x32103296928621868194938443818261984198218130 box5620_10_gram136_run16_eq (box5620_10_gram136_run24_eq)))

def box5620_10_gram136 : Tree 12 := .close 27 0x321032969286218681949384438182619841982181302130321083969286218680628291984180318130806282918031839681949321
private theorem box5620_10_gram136_checked : box5620_10_gram136.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram126_right = true :=
  Tree.checkToFrom_close_eq box5620_10_gram136_run (by decide +kernel)

def box5620_10_gram126 : Tree 12 := .split 6 0x93767693a397937676939073 1 9 (66115196030450) box5620_10_gram127 box5620_10_gram136
theorem box5620_10_gram126_checked : box5620_10_gram126.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram92_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram126_run box5620_10_gram126_left_eq box5620_10_gram126_right_eq box5620_10_gram127_checked box5620_10_gram136_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
