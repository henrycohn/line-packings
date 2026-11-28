module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16963Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16963Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 16963 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box16963_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row16963Pattern row16963Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box16963_4_start : Option (Grid 12) := box16963_4_startRows.map Grid.ofRows
private theorem box16963_4_start_eq : (some (angleStart row16963Pattern row16963Cuts (207851678114774, 208221114021707))) = box16963_4_start := by decide +kernel

private def box16963_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_4_start.bind (run row16963Orientation.signs 6 0xa742402121403210a2b56542))).map Grid.toRows)
private def box16963_4_gram0_run0 : Option (Grid 12) := box16963_4_gram0_run0Rows.map Grid.ofRows
private theorem box16963_4_gram0_run0_eq : (box16963_4_start.bind (run row16963Orientation.signs 6 0xa742402121403210a2b56542)) = box16963_4_gram0_run0 := by decide +kernel

private theorem box16963_4_gram0_run : box16963_4_start.bind (run row16963Orientation.signs 6 0xa742402121403210a2b56542) = box16963_4_gram0_run0 :=
  box16963_4_gram0_run0_eq

private def box16963_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_4_gram0_run0 0 0 0 4 (69737818796687) false).map Grid.toRows)
private def box16963_4_gram0_left : Option (Grid 12) := box16963_4_gram0_leftRows.map Grid.ofRows
private theorem box16963_4_gram0_left_eq : splitChild? row16963Orientation.signs box16963_4_gram0_run0 0 0 0 4 (69737818796687) false = box16963_4_gram0_left := by decide +kernel

private def box16963_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_4_gram0_run0 0 0 0 4 (69737818796687) true).map Grid.toRows)
private def box16963_4_gram0_right : Option (Grid 12) := box16963_4_gram0_rightRows.map Grid.ofRows
private theorem box16963_4_gram0_right_eq : splitChild? row16963Orientation.signs box16963_4_gram0_run0 0 0 0 4 (69737818796687) true = box16963_4_gram0_right := by decide +kernel

private def box16963_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_4_gram0_left.bind (run row16963Orientation.signs 5 0x94609260607270427064))).map Grid.toRows)
private def box16963_4_gram1_run0 : Option (Grid 12) := box16963_4_gram1_run0Rows.map Grid.ofRows
private theorem box16963_4_gram1_run0_eq : (box16963_4_gram0_left.bind (run row16963Orientation.signs 5 0x94609260607270427064)) = box16963_4_gram1_run0 := by decide +kernel

private theorem box16963_4_gram1_run : box16963_4_gram0_left.bind (run row16963Orientation.signs 5 0x94609260607270427064) = box16963_4_gram1_run0 :=
  box16963_4_gram1_run0_eq

private def box16963_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_4_gram1_run0 0 0 0 4 (47616894600892) false).map Grid.toRows)
private def box16963_4_gram1_left : Option (Grid 12) := box16963_4_gram1_leftRows.map Grid.ofRows
private theorem box16963_4_gram1_left_eq : splitChild? row16963Orientation.signs box16963_4_gram1_run0 0 0 0 4 (47616894600892) false = box16963_4_gram1_left := by decide +kernel

private def box16963_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_4_gram1_run0 0 0 0 4 (47616894600892) true).map Grid.toRows)
private def box16963_4_gram1_right : Option (Grid 12) := box16963_4_gram1_rightRows.map Grid.ofRows
private theorem box16963_4_gram1_right_eq : splitChild? row16963Orientation.signs box16963_4_gram1_run0 0 0 0 4 (47616894600892) true = box16963_4_gram1_right := by decide +kernel

private def box16963_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_4_gram1_left.bind (run row16963Orientation.signs 32 0x70b8b7a580757562a7426542b0425042a732b7813240a31054baa276b4a5b2a5738543858475a254b76275626542b142a042a640534054baa3975397a2b5b4a5b2a5738575626542a0425042b4909460846095405340a31054ba53b9b086a276a2b5b4a5b2a58075b342b0425042b690b490a640954054bab0a6a276a2b5b2a5b1a4a794a094904365b2b4a2b042a0425042b4909460a640a140b0a6a2b5b4a5b2a5a094904354a2b6427342b042a042b097a276a2b5b4a5b2a5a79454a2807143219460a276a2b5b2a5a794a2946072704294609240324021404310))).map Grid.toRows)
private def box16963_4_gram2_run0 : Option (Grid 12) := box16963_4_gram2_run0Rows.map Grid.ofRows
private theorem box16963_4_gram2_run0_eq : (box16963_4_gram1_left.bind (run row16963Orientation.signs 32 0x70b8b7a580757562a7426542b0425042a732b7813240a31054baa276b4a5b2a5738543858475a254b76275626542b142a042a640534054baa3975397a2b5b4a5b2a5738575626542a0425042b4909460846095405340a31054ba53b9b086a276a2b5b4a5b2a58075b342b0425042b690b490a640954054bab0a6a276a2b5b2a5b1a4a794a094904365b2b4a2b042a0425042b4909460a640a140b0a6a2b5b4a5b2a5a094904354a2b6427342b042a042b097a276a2b5b4a5b2a5a79454a2807143219460a276a2b5b2a5a794a2946072704294609240324021404310)) = box16963_4_gram2_run0 := by decide +kernel

private def box16963_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_4_gram2_run0.bind (run row16963Orientation.signs 32 0x70b8b7a580757562a7426542b0425042a732b7813240a31054baa276b4a5b2a5738543858475a254b76275626542b142a042a640534054baa3975397a2b5b4a5b2a5738575626542a0425042b4909460846095405340a31054ba53b9b086a276a2b5b4a5b2a58075b342b0425042b690b490a640954054bab0a6a276a2b5b2a5b1a4a794a094904365b2b4a2b042a0425042b4909460a640a140b0a6))).map Grid.toRows)
private def box16963_4_gram2_run32 : Option (Grid 12) := box16963_4_gram2_run32Rows.map Grid.ofRows
private theorem box16963_4_gram2_run32_eq : (box16963_4_gram2_run0.bind (run row16963Orientation.signs 32 0x70b8b7a580757562a7426542b0425042a732b7813240a31054baa276b4a5b2a5738543858475a254b76275626542b142a042a640534054baa3975397a2b5b4a5b2a5738575626542a0425042b4909460846095405340a31054ba53b9b086a276a2b5b4a5b2a58075b342b0425042b690b490a640954054bab0a6a276a2b5b2a5b1a4a794a094904365b2b4a2b042a0425042b4909460a640a140b0a6)) = box16963_4_gram2_run32 := by decide +kernel

private def box16963_4_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_4_gram2_run32.bind (run row16963Orientation.signs 32 0x70b8b7a580757562a7426542b0425042a732b7813240a31054baa276b4a5b2a5738543858475a254b76275626542b142a042a640534054baa3975397a2b5b4a5b2a5738575626542a0425042b4909460846095405340a31054ba53b9))).map Grid.toRows)
private def box16963_4_gram2_run64 : Option (Grid 12) := box16963_4_gram2_run64Rows.map Grid.ofRows
private theorem box16963_4_gram2_run64_eq : (box16963_4_gram2_run32.bind (run row16963Orientation.signs 32 0x70b8b7a580757562a7426542b0425042a732b7813240a31054baa276b4a5b2a5738543858475a254b76275626542b142a042a640534054baa3975397a2b5b4a5b2a5738575626542a0425042b4909460846095405340a31054ba53b9)) = box16963_4_gram2_run64 := by decide +kernel

private def box16963_4_gram2_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_4_gram2_run64.bind (run row16963Orientation.signs 14 0x70b8b7a580757562a7426542b0425042a732b7813240a31054baa276))).map Grid.toRows)
private def box16963_4_gram2_run96 : Option (Grid 12) := box16963_4_gram2_run96Rows.map Grid.ofRows
private theorem box16963_4_gram2_run96_eq : (box16963_4_gram2_run64.bind (run row16963Orientation.signs 14 0x70b8b7a580757562a7426542b0425042a732b7813240a31054baa276)) = box16963_4_gram2_run96 := by decide +kernel

private theorem box16963_4_gram2_run : box16963_4_gram1_left.bind (run row16963Orientation.signs 110 0x70b8b7a580757562a7426542b0425042a732b7813240a31054baa276b4a5b2a5738543858475a254b76275626542b142a042a640534054baa3975397a2b5b4a5b2a5738575626542a0425042b4909460846095405340a31054ba53b9b086a276a2b5b4a5b2a58075b342b0425042b690b490a640954054bab0a6a276a2b5b2a5b1a4a794a094904365b2b4a2b042a0425042b4909460a640a140b0a6a2b5b4a5b2a5a094904354a2b6427342b042a042b097a276a2b5b4a5b2a5a79454a2807143219460a276a2b5b2a5a794a2946072704294609240324021404310) = box16963_4_gram2_run96 :=
  run_from_eq row16963Orientation.signs 32 78 0x70b8b7a580757562a7426542b0425042a732b7813240a31054baa276b4a5b2a5738543858475a254b76275626542b142a042a640534054baa3975397a2b5b4a5b2a5738575626542a0425042b4909460846095405340a31054ba53b9b086a276a2b5b4a5b2a58075b342b0425042b690b490a640954054bab0a6a276a2b5b2a5b1a4a794a094904365b2b4a2b042a0425042b4909460a640a140b0a6a2b5b4a5b2a5a094904354a2b6427342b042a042b097a276a2b5b4a5b2a5a79454a2807143219460a276a2b5b2a5a794a2946072704294609240324021404310 box16963_4_gram2_run0_eq (run_from_eq row16963Orientation.signs 32 46 0x70b8b7a580757562a7426542b0425042a732b7813240a31054baa276b4a5b2a5738543858475a254b76275626542b142a042a640534054baa3975397a2b5b4a5b2a5738575626542a0425042b4909460846095405340a31054ba53b9b086a276a2b5b4a5b2a58075b342b0425042b690b490a640954054bab0a6a276a2b5b2a5b1a4a794a094904365b2b4a2b042a0425042b4909460a640a140b0a6 box16963_4_gram2_run32_eq (run_from_eq row16963Orientation.signs 32 14 0x70b8b7a580757562a7426542b0425042a732b7813240a31054baa276b4a5b2a5738543858475a254b76275626542b142a042a640534054baa3975397a2b5b4a5b2a5738575626542a0425042b4909460846095405340a31054ba53b9 box16963_4_gram2_run64_eq (box16963_4_gram2_run96_eq)))

def box16963_4_gram2 : Tree 12 := .close 110 0x70b8b7a580757562a7426542b0425042a732b7813240a31054baa276b4a5b2a5738543858475a254b76275626542b142a042a640534054baa3975397a2b5b4a5b2a5738575626542a0425042b4909460846095405340a31054ba53b9b086a276a2b5b4a5b2a58075b342b0425042b690b490a640954054bab0a6a276a2b5b2a5b1a4a794a094904365b2b4a2b042a0425042b4909460a640a140b0a6a2b5b4a5b2a5a094904354a2b6427342b042a042b097a276a2b5b4a5b2a5a79454a2807143219460a276a2b5b2a5a794a2946072704294609240324021404310
private theorem box16963_4_gram2_checked : box16963_4_gram2.checkToFrom row16963Orientation.signs (fun _ => false) box16963_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box16963_4_gram2_run (by decide +kernel)

private def box16963_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_4_gram1_right.bind (run row16963Orientation.signs 32 0xb487b4a584b2b472b7625462b781b690b490b0a9b4a5b2a5a094904365b254a2b1a2b762b142a142b042a042b432b097a276a2b5b7a5b4a5b2a5a79454a29460a276a2b5b2a5a79490436582843282719460b186a276a2b5b2a5a794a2947164924390436142946092609043617260727042324021404310))).map Grid.toRows)
private def box16963_4_gram3_run0 : Option (Grid 12) := box16963_4_gram3_run0Rows.map Grid.ofRows
private theorem box16963_4_gram3_run0_eq : (box16963_4_gram1_right.bind (run row16963Orientation.signs 32 0xb487b4a584b2b472b7625462b781b690b490b0a9b4a5b2a5a094904365b254a2b1a2b762b142a142b042a042b432b097a276a2b5b7a5b4a5b2a5a79454a29460a276a2b5b2a5a79490436582843282719460b186a276a2b5b2a5a794a2947164924390436142946092609043617260727042324021404310)) = box16963_4_gram3_run0 := by decide +kernel

private def box16963_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_4_gram3_run0.bind (run row16963Orientation.signs 28 0xb487b4a584b2b472b7625462b781b690b490b0a9b4a5b2a5a094904365b254a2b1a2b762b142a142b042a042b432b097a276a2b5b7a5b4a5))).map Grid.toRows)
private def box16963_4_gram3_run32 : Option (Grid 12) := box16963_4_gram3_run32Rows.map Grid.ofRows
private theorem box16963_4_gram3_run32_eq : (box16963_4_gram3_run0.bind (run row16963Orientation.signs 28 0xb487b4a584b2b472b7625462b781b690b490b0a9b4a5b2a5a094904365b254a2b1a2b762b142a142b042a042b432b097a276a2b5b7a5b4a5)) = box16963_4_gram3_run32 := by decide +kernel

private theorem box16963_4_gram3_run : box16963_4_gram1_right.bind (run row16963Orientation.signs 60 0xb487b4a584b2b472b7625462b781b690b490b0a9b4a5b2a5a094904365b254a2b1a2b762b142a142b042a042b432b097a276a2b5b7a5b4a5b2a5a79454a29460a276a2b5b2a5a79490436582843282719460b186a276a2b5b2a5a794a2947164924390436142946092609043617260727042324021404310) = box16963_4_gram3_run32 :=
  run_from_eq row16963Orientation.signs 32 28 0xb487b4a584b2b472b7625462b781b690b490b0a9b4a5b2a5a094904365b254a2b1a2b762b142a142b042a042b432b097a276a2b5b7a5b4a5b2a5a79454a29460a276a2b5b2a5a79490436582843282719460b186a276a2b5b2a5a794a2947164924390436142946092609043617260727042324021404310 box16963_4_gram3_run0_eq (box16963_4_gram3_run32_eq)

def box16963_4_gram3 : Tree 12 := .close 60 0xb487b4a584b2b472b7625462b781b690b490b0a9b4a5b2a5a094904365b254a2b1a2b762b142a142b042a042b432b097a276a2b5b7a5b4a5b2a5a79454a29460a276a2b5b2a5a79490436582843282719460b186a276a2b5b2a5a794a2947164924390436142946092609043617260727042324021404310
private theorem box16963_4_gram3_checked : box16963_4_gram3.checkToFrom row16963Orientation.signs (fun _ => false) box16963_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box16963_4_gram3_run (by decide +kernel)

def box16963_4_gram1 : Tree 12 := .split 5 0x94609260607270427064 0 4 (47616894600892) box16963_4_gram2 box16963_4_gram3
private theorem box16963_4_gram1_checked : box16963_4_gram1.checkToFrom row16963Orientation.signs (fun _ => false) box16963_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box16963_4_gram1_run box16963_4_gram1_left_eq box16963_4_gram1_right_eq box16963_4_gram2_checked box16963_4_gram3_checked

private def box16963_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_4_gram0_right.bind (run row16963Orientation.signs 20 0x50766582827165702140716461427042402121404021214040212140706461726042504240212140))).map Grid.toRows)
private def box16963_4_gram4_run0 : Option (Grid 12) := box16963_4_gram4_run0Rows.map Grid.ofRows
private theorem box16963_4_gram4_run0_eq : (box16963_4_gram0_right.bind (run row16963Orientation.signs 20 0x50766582827165702140716461427042402121404021214040212140706461726042504240212140)) = box16963_4_gram4_run0 := by decide +kernel

private theorem box16963_4_gram4_run : box16963_4_gram0_right.bind (run row16963Orientation.signs 20 0x50766582827165702140716461427042402121404021214040212140706461726042504240212140) = box16963_4_gram4_run0 :=
  box16963_4_gram4_run0_eq

private def box16963_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_4_gram4_run0 0 0 0 4 (85668225243724) false).map Grid.toRows)
private def box16963_4_gram4_left : Option (Grid 12) := box16963_4_gram4_leftRows.map Grid.ofRows
private theorem box16963_4_gram4_left_eq : splitChild? row16963Orientation.signs box16963_4_gram4_run0 0 0 0 4 (85668225243724) false = box16963_4_gram4_left := by decide +kernel

private def box16963_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_4_gram4_run0 0 0 0 4 (85668225243724) true).map Grid.toRows)
private def box16963_4_gram4_right : Option (Grid 12) := box16963_4_gram4_rightRows.map Grid.ofRows
private theorem box16963_4_gram4_right_eq : splitChild? row16963Orientation.signs box16963_4_gram4_run0 0 0 0 4 (85668225243724) true = box16963_4_gram4_right := by decide +kernel

private def box16963_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_4_gram4_left.bind (run row16963Orientation.signs 23 0x42a5a276a79454329760946053875386658260727342634270428271657063405340324021405420532043103210))).map Grid.toRows)
private def box16963_4_gram5_run0 : Option (Grid 12) := box16963_4_gram5_run0Rows.map Grid.ofRows
private theorem box16963_4_gram5_run0_eq : (box16963_4_gram4_left.bind (run row16963Orientation.signs 23 0x42a5a276a79454329760946053875386658260727342634270428271657063405340324021405420532043103210)) = box16963_4_gram5_run0 := by decide +kernel

private theorem box16963_4_gram5_run : box16963_4_gram4_left.bind (run row16963Orientation.signs 23 0x42a5a276a79454329760946053875386658260727342634270428271657063405340324021405420532043103210) = box16963_4_gram5_run0 :=
  box16963_4_gram5_run0_eq

def box16963_4_gram5 : Tree 12 := .close 23 0x42a5a276a79454329760946053875386658260727342634270428271657063405340324021405420532043103210
private theorem box16963_4_gram5_checked : box16963_4_gram5.checkToFrom row16963Orientation.signs (fun _ => false) box16963_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box16963_4_gram5_run (by decide +kernel)

private def box16963_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_4_gram4_right.bind (run row16963Orientation.signs 32 0x10838063815353825182607281528052827182518521867051706340324021405320512043103210538650767164807365828052734263426142704260428271402153403240214054204310))).map Grid.toRows)
private def box16963_4_gram6_run0 : Option (Grid 12) := box16963_4_gram6_run0Rows.map Grid.ofRows
private theorem box16963_4_gram6_run0_eq : (box16963_4_gram4_right.bind (run row16963Orientation.signs 32 0x10838063815353825182607281528052827182518521867051706340324021405320512043103210538650767164807365828052734263426142704260428271402153403240214054204310)) = box16963_4_gram6_run0 := by decide +kernel

private def box16963_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_4_gram6_run0.bind (run row16963Orientation.signs 6 0x108380638153538251826072))).map Grid.toRows)
private def box16963_4_gram6_run32 : Option (Grid 12) := box16963_4_gram6_run32Rows.map Grid.ofRows
private theorem box16963_4_gram6_run32_eq : (box16963_4_gram6_run0.bind (run row16963Orientation.signs 6 0x108380638153538251826072)) = box16963_4_gram6_run32 := by decide +kernel

private theorem box16963_4_gram6_run : box16963_4_gram4_right.bind (run row16963Orientation.signs 38 0x10838063815353825182607281528052827182518521867051706340324021405320512043103210538650767164807365828052734263426142704260428271402153403240214054204310) = box16963_4_gram6_run32 :=
  run_from_eq row16963Orientation.signs 32 6 0x10838063815353825182607281528052827182518521867051706340324021405320512043103210538650767164807365828052734263426142704260428271402153403240214054204310 box16963_4_gram6_run0_eq (box16963_4_gram6_run32_eq)

def box16963_4_gram6 : Tree 12 := .close 38 0x10838063815353825182607281528052827182518521867051706340324021405320512043103210538650767164807365828052734263426142704260428271402153403240214054204310
private theorem box16963_4_gram6_checked : box16963_4_gram6.checkToFrom row16963Orientation.signs (fun _ => false) box16963_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box16963_4_gram6_run (by decide +kernel)

def box16963_4_gram4 : Tree 12 := .split 20 0x50766582827165702140716461427042402121404021214040212140706461726042504240212140 0 4 (85668225243724) box16963_4_gram5 box16963_4_gram6
private theorem box16963_4_gram4_checked : box16963_4_gram4.checkToFrom row16963Orientation.signs (fun _ => false) box16963_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box16963_4_gram4_run box16963_4_gram4_left_eq box16963_4_gram4_right_eq box16963_4_gram5_checked box16963_4_gram6_checked

def box16963_4_gram0 : Tree 12 := .split 6 0xa742402121403210a2b56542 0 4 (69737818796687) box16963_4_gram1 box16963_4_gram4
private theorem box16963_4_gram0_checked : box16963_4_gram0.checkToFrom row16963Orientation.signs (fun _ => false) box16963_4_start = true :=
  Tree.checkToFrom_split_eq box16963_4_gram0_run box16963_4_gram0_left_eq box16963_4_gram0_right_eq box16963_4_gram1_checked box16963_4_gram4_checked

def box16963_4 : CoherenceTree 12 := .box box16963_4_gram0

theorem box16963_4_checked : box16963_4.withAngles row16963Pattern row16963Orientation.signs row16963Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row16963Pattern) (s := row16963Orientation.signs) (cuts := row16963Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box16963_4_gram0)
    box16963_4_start_eq box16963_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
