module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

/-! # Gram checks for row 36647 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_11_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram273_right.bind (run row36647Orientation.signs 3 0x6194915442a6))).map Grid.toRows)
private def box36647_11_gram315_run0 : Option (Grid 11) := box36647_11_gram315_run0Rows.map Grid.ofRows
private theorem box36647_11_gram315_run0_eq : (box36647_11_gram273_right.bind (run row36647Orientation.signs 3 0x6194915442a6)) = box36647_11_gram315_run0 := by decide +kernel

private theorem box36647_11_gram315_run : box36647_11_gram273_right.bind (run row36647Orientation.signs 3 0x6194915442a6) = box36647_11_gram315_run0 :=
  box36647_11_gram315_run0_eq

private def box36647_11_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram315_run0 0 0 5 6 (124518222493661) false).map Grid.toRows)
private def box36647_11_gram315_left : Option (Grid 11) := box36647_11_gram315_leftRows.map Grid.ofRows
private theorem box36647_11_gram315_left_eq : splitChild? row36647Orientation.signs box36647_11_gram315_run0 0 0 5 6 (124518222493661) false = box36647_11_gram315_left := by decide +kernel

private def box36647_11_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram315_run0 0 0 5 6 (124518222493661) true).map Grid.toRows)
private def box36647_11_gram315_right : Option (Grid 11) := box36647_11_gram315_rightRows.map Grid.ofRows
private theorem box36647_11_gram315_right_eq : splitChild? row36647Orientation.signs box36647_11_gram315_run0 0 0 5 6 (124518222493661) true = box36647_11_gram315_right := by decide +kernel

private def box36647_11_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram315_left.bind (run row36647Orientation.signs 8 0x85a6749586949564605286a142a686a481946452a46195415021a165986491646154215442a66194915464526152425142a6a4652165619495649154a45264526152425121a6a26542659564))).map Grid.toRows)
private def box36647_11_gram316_run0 : Option (Grid 11) := box36647_11_gram316_run0Rows.map Grid.ofRows
private theorem box36647_11_gram316_run0_eq : (box36647_11_gram315_left.bind (run row36647Orientation.signs 8 0x85a6749586949564605286a142a686a481946452a46195415021a165986491646154215442a66194915464526152425142a6a4652165619495649154a45264526152425121a6a26542659564)) = box36647_11_gram316_run0 := by decide +kernel

private def box36647_11_gram316_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram316_run0.bind (run row36647Orientation.signs 8 0x85a6749586949564605286a142a686a481946452a46195415021a165986491646154215442a66194915464526152425142a6a4652165619495649154))).map Grid.toRows)
private def box36647_11_gram316_run8 : Option (Grid 11) := box36647_11_gram316_run8Rows.map Grid.ofRows
private theorem box36647_11_gram316_run8_eq : (box36647_11_gram316_run0.bind (run row36647Orientation.signs 8 0x85a6749586949564605286a142a686a481946452a46195415021a165986491646154215442a66194915464526152425142a6a4652165619495649154)) = box36647_11_gram316_run8 := by decide +kernel

private def box36647_11_gram316_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram316_run8.bind (run row36647Orientation.signs 8 0x85a6749586949564605286a142a686a481946452a46195415021a165986491646154215442a6619491546452))).map Grid.toRows)
private def box36647_11_gram316_run16 : Option (Grid 11) := box36647_11_gram316_run16Rows.map Grid.ofRows
private theorem box36647_11_gram316_run16_eq : (box36647_11_gram316_run8.bind (run row36647Orientation.signs 8 0x85a6749586949564605286a142a686a481946452a46195415021a165986491646154215442a6619491546452)) = box36647_11_gram316_run16 := by decide +kernel

private def box36647_11_gram316_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram316_run16.bind (run row36647Orientation.signs 8 0x85a6749586949564605286a142a686a481946452a46195415021a165))).map Grid.toRows)
private def box36647_11_gram316_run24 : Option (Grid 11) := box36647_11_gram316_run24Rows.map Grid.ofRows
private theorem box36647_11_gram316_run24_eq : (box36647_11_gram316_run16.bind (run row36647Orientation.signs 8 0x85a6749586949564605286a142a686a481946452a46195415021a165)) = box36647_11_gram316_run24 := by decide +kernel

private def box36647_11_gram316_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram316_run24.bind (run row36647Orientation.signs 6 0x85a6749586949564605286a1))).map Grid.toRows)
private def box36647_11_gram316_run32 : Option (Grid 11) := box36647_11_gram316_run32Rows.map Grid.ofRows
private theorem box36647_11_gram316_run32_eq : (box36647_11_gram316_run24.bind (run row36647Orientation.signs 6 0x85a6749586949564605286a1)) = box36647_11_gram316_run32 := by decide +kernel

private theorem box36647_11_gram316_run : box36647_11_gram315_left.bind (run row36647Orientation.signs 38 0x85a6749586949564605286a142a686a481946452a46195415021a165986491646154215442a66194915464526152425142a6a4652165619495649154a45264526152425121a6a26542659564) = box36647_11_gram316_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x85a6749586949564605286a142a686a481946452a46195415021a165986491646154215442a66194915464526152425142a6a4652165619495649154a45264526152425121a6a26542659564 box36647_11_gram316_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x85a6749586949564605286a142a686a481946452a46195415021a165986491646154215442a66194915464526152425142a6a4652165619495649154 box36647_11_gram316_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x85a6749586949564605286a142a686a481946452a46195415021a165986491646154215442a6619491546452 box36647_11_gram316_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x85a6749586949564605286a142a686a481946452a46195415021a165 box36647_11_gram316_run24_eq (box36647_11_gram316_run32_eq))))

private def box36647_11_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram316_run32 0 0 4 5 (37184014893587) false).map Grid.toRows)
private def box36647_11_gram316_left : Option (Grid 11) := box36647_11_gram316_leftRows.map Grid.ofRows
private theorem box36647_11_gram316_left_eq : splitChild? row36647Orientation.signs box36647_11_gram316_run32 0 0 4 5 (37184014893587) false = box36647_11_gram316_left := by decide +kernel

private def box36647_11_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram316_run32 0 0 4 5 (37184014893587) true).map Grid.toRows)
private def box36647_11_gram316_right : Option (Grid 11) := box36647_11_gram316_rightRows.map Grid.ofRows
private theorem box36647_11_gram316_right_eq : splitChild? row36647Orientation.signs box36647_11_gram316_run32 0 0 4 5 (37184014893587) true = box36647_11_gram316_right := by decide +kernel

private def box36647_11_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram316_left.bind (run row36647Orientation.signs 8 0x5210509885a621a69075a265a16586945074986495646154708364526152874286a1806140519541654190415021821082a982a681a621a67495a2654265a165806586948194a96498649564856491649254725461546452615260526542506142514051))).map Grid.toRows)
private def box36647_11_gram317_run0 : Option (Grid 11) := box36647_11_gram317_run0Rows.map Grid.ofRows
private theorem box36647_11_gram317_run0_eq : (box36647_11_gram316_left.bind (run row36647Orientation.signs 8 0x5210509885a621a69075a265a16586945074986495646154708364526152874286a1806140519541654190415021821082a982a681a621a67495a2654265a165806586948194a96498649564856491649254725461546452615260526542506142514051)) = box36647_11_gram317_run0 := by decide +kernel

private def box36647_11_gram317_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram317_run0.bind (run row36647Orientation.signs 8 0x5210509885a621a69075a265a16586945074986495646154708364526152874286a1806140519541654190415021821082a982a681a621a67495a2654265a165806586948194a964986495648564916492547254))).map Grid.toRows)
private def box36647_11_gram317_run8 : Option (Grid 11) := box36647_11_gram317_run8Rows.map Grid.ofRows
private theorem box36647_11_gram317_run8_eq : (box36647_11_gram317_run0.bind (run row36647Orientation.signs 8 0x5210509885a621a69075a265a16586945074986495646154708364526152874286a1806140519541654190415021821082a982a681a621a67495a2654265a165806586948194a964986495648564916492547254)) = box36647_11_gram317_run8 := by decide +kernel

private def box36647_11_gram317_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram317_run8.bind (run row36647Orientation.signs 8 0x5210509885a621a69075a265a16586945074986495646154708364526152874286a1806140519541654190415021821082a982a681a621a67495a2654265a16580658694))).map Grid.toRows)
private def box36647_11_gram317_run16 : Option (Grid 11) := box36647_11_gram317_run16Rows.map Grid.ofRows
private theorem box36647_11_gram317_run16_eq : (box36647_11_gram317_run8.bind (run row36647Orientation.signs 8 0x5210509885a621a69075a265a16586945074986495646154708364526152874286a1806140519541654190415021821082a982a681a621a67495a2654265a16580658694)) = box36647_11_gram317_run16 := by decide +kernel

private def box36647_11_gram317_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram317_run16.bind (run row36647Orientation.signs 8 0x5210509885a621a69075a265a16586945074986495646154708364526152874286a1806140519541654190415021821082a982a6))).map Grid.toRows)
private def box36647_11_gram317_run24 : Option (Grid 11) := box36647_11_gram317_run24Rows.map Grid.ofRows
private theorem box36647_11_gram317_run24_eq : (box36647_11_gram317_run16.bind (run row36647Orientation.signs 8 0x5210509885a621a69075a265a16586945074986495646154708364526152874286a1806140519541654190415021821082a982a6)) = box36647_11_gram317_run24 := by decide +kernel

private def box36647_11_gram317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram317_run24.bind (run row36647Orientation.signs 8 0x5210509885a621a69075a265a16586945074986495646154708364526152874286a18061))).map Grid.toRows)
private def box36647_11_gram317_run32 : Option (Grid 11) := box36647_11_gram317_run32Rows.map Grid.ofRows
private theorem box36647_11_gram317_run32_eq : (box36647_11_gram317_run24.bind (run row36647Orientation.signs 8 0x5210509885a621a69075a265a16586945074986495646154708364526152874286a18061)) = box36647_11_gram317_run32 := by decide +kernel

private def box36647_11_gram317_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram317_run32.bind (run row36647Orientation.signs 8 0x5210509885a621a69075a265a165869450749864))).map Grid.toRows)
private def box36647_11_gram317_run40 : Option (Grid 11) := box36647_11_gram317_run40Rows.map Grid.ofRows
private theorem box36647_11_gram317_run40_eq : (box36647_11_gram317_run32.bind (run row36647Orientation.signs 8 0x5210509885a621a69075a265a165869450749864)) = box36647_11_gram317_run40 := by decide +kernel

private def box36647_11_gram317_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram317_run40.bind (run row36647Orientation.signs 2 0x52105098))).map Grid.toRows)
private def box36647_11_gram317_run48 : Option (Grid 11) := box36647_11_gram317_run48Rows.map Grid.ofRows
private theorem box36647_11_gram317_run48_eq : (box36647_11_gram317_run40.bind (run row36647Orientation.signs 2 0x52105098)) = box36647_11_gram317_run48 := by decide +kernel

private theorem box36647_11_gram317_run : box36647_11_gram316_left.bind (run row36647Orientation.signs 50 0x5210509885a621a69075a265a16586945074986495646154708364526152874286a1806140519541654190415021821082a982a681a621a67495a2654265a165806586948194a96498649564856491649254725461546452615260526542506142514051) = box36647_11_gram317_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0x5210509885a621a69075a265a16586945074986495646154708364526152874286a1806140519541654190415021821082a982a681a621a67495a2654265a165806586948194a96498649564856491649254725461546452615260526542506142514051 box36647_11_gram317_run0_eq (run_from_eq row36647Orientation.signs 8 34 0x5210509885a621a69075a265a16586945074986495646154708364526152874286a1806140519541654190415021821082a982a681a621a67495a2654265a165806586948194a964986495648564916492547254 box36647_11_gram317_run8_eq (run_from_eq row36647Orientation.signs 8 26 0x5210509885a621a69075a265a16586945074986495646154708364526152874286a1806140519541654190415021821082a982a681a621a67495a2654265a16580658694 box36647_11_gram317_run16_eq (run_from_eq row36647Orientation.signs 8 18 0x5210509885a621a69075a265a16586945074986495646154708364526152874286a1806140519541654190415021821082a982a6 box36647_11_gram317_run24_eq (run_from_eq row36647Orientation.signs 8 10 0x5210509885a621a69075a265a16586945074986495646154708364526152874286a18061 box36647_11_gram317_run32_eq (run_from_eq row36647Orientation.signs 8 2 0x5210509885a621a69075a265a165869450749864 box36647_11_gram317_run40_eq (box36647_11_gram317_run48_eq))))))

def box36647_11_gram317 : Tree 11 := .close 50 0x5210509885a621a69075a265a16586945074986495646154708364526152874286a1806140519541654190415021821082a982a681a621a67495a2654265a165806586948194a96498649564856491649254725461546452615260526542506142514051
private theorem box36647_11_gram317_checked : box36647_11_gram317.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram316_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram317_run (by decide +kernel)

private def box36647_11_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram316_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_11_gram318_run0 : Option (Grid 11) := box36647_11_gram318_run0Rows.map Grid.ofRows
private theorem box36647_11_gram318_run0_eq : (box36647_11_gram316_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_11_gram318_run0 := by decide +kernel

private theorem box36647_11_gram318_run : box36647_11_gram316_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_11_gram318_run0 :=
  box36647_11_gram318_run0_eq

def box36647_11_gram318 : Tree 11 := .close 1 0x6541
private theorem box36647_11_gram318_checked : box36647_11_gram318.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram316_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram318_run (by decide +kernel)

def box36647_11_gram316 : Tree 11 := .split 38 0x85a6749586949564605286a142a686a481946452a46195415021a165986491646154215442a66194915464526152425142a6a4652165619495649154a45264526152425121a6a26542659564 4 5 (37184014893587) box36647_11_gram317 box36647_11_gram318
private theorem box36647_11_gram316_checked : box36647_11_gram316.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram315_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram316_run box36647_11_gram316_left_eq box36647_11_gram316_right_eq box36647_11_gram317_checked box36647_11_gram318_checked

private def box36647_11_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram315_right.bind (run row36647Orientation.signs 8 0x216561949154615221a66194956491546452425121a66194956491546452425121a66194956491546452425121a66194956491546452425121a6619495646452425121a66194915495646452425121a66194915495646452425121a6426561949154615242a621a5a2659564))).map Grid.toRows)
private def box36647_11_gram319_run0 : Option (Grid 11) := box36647_11_gram319_run0Rows.map Grid.ofRows
private theorem box36647_11_gram319_run0_eq : (box36647_11_gram315_right.bind (run row36647Orientation.signs 8 0x216561949154615221a66194956491546452425121a66194956491546452425121a66194956491546452425121a66194956491546452425121a6619495646452425121a66194915495646452425121a66194915495646452425121a6426561949154615242a621a5a2659564)) = box36647_11_gram319_run0 := by decide +kernel

private def box36647_11_gram319_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram319_run0.bind (run row36647Orientation.signs 8 0x216561949154615221a66194956491546452425121a66194956491546452425121a66194956491546452425121a66194956491546452425121a6619495646452425121a66194915495646452425121a66194915495646452425121a6))).map Grid.toRows)
private def box36647_11_gram319_run8 : Option (Grid 11) := box36647_11_gram319_run8Rows.map Grid.ofRows
private theorem box36647_11_gram319_run8_eq : (box36647_11_gram319_run0.bind (run row36647Orientation.signs 8 0x216561949154615221a66194956491546452425121a66194956491546452425121a66194956491546452425121a66194956491546452425121a6619495646452425121a66194915495646452425121a66194915495646452425121a6)) = box36647_11_gram319_run8 := by decide +kernel

private def box36647_11_gram319_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram319_run8.bind (run row36647Orientation.signs 8 0x216561949154615221a66194956491546452425121a66194956491546452425121a66194956491546452425121a66194956491546452425121a6619495646452425121a66194915495646452))).map Grid.toRows)
private def box36647_11_gram319_run16 : Option (Grid 11) := box36647_11_gram319_run16Rows.map Grid.ofRows
private theorem box36647_11_gram319_run16_eq : (box36647_11_gram319_run8.bind (run row36647Orientation.signs 8 0x216561949154615221a66194956491546452425121a66194956491546452425121a66194956491546452425121a66194956491546452425121a6619495646452425121a66194915495646452)) = box36647_11_gram319_run16 := by decide +kernel

private def box36647_11_gram319_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram319_run16.bind (run row36647Orientation.signs 8 0x216561949154615221a66194956491546452425121a66194956491546452425121a66194956491546452425121a66194956491546452425121a66194))).map Grid.toRows)
private def box36647_11_gram319_run24 : Option (Grid 11) := box36647_11_gram319_run24Rows.map Grid.ofRows
private theorem box36647_11_gram319_run24_eq : (box36647_11_gram319_run16.bind (run row36647Orientation.signs 8 0x216561949154615221a66194956491546452425121a66194956491546452425121a66194956491546452425121a66194956491546452425121a66194)) = box36647_11_gram319_run24 := by decide +kernel

private def box36647_11_gram319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram319_run24.bind (run row36647Orientation.signs 8 0x216561949154615221a66194956491546452425121a66194956491546452425121a661949564915464524251))).map Grid.toRows)
private def box36647_11_gram319_run32 : Option (Grid 11) := box36647_11_gram319_run32Rows.map Grid.ofRows
private theorem box36647_11_gram319_run32_eq : (box36647_11_gram319_run24.bind (run row36647Orientation.signs 8 0x216561949154615221a66194956491546452425121a66194956491546452425121a661949564915464524251)) = box36647_11_gram319_run32 := by decide +kernel

private def box36647_11_gram319_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram319_run32.bind (run row36647Orientation.signs 8 0x216561949154615221a66194956491546452425121a6619495649154))).map Grid.toRows)
private def box36647_11_gram319_run40 : Option (Grid 11) := box36647_11_gram319_run40Rows.map Grid.ofRows
private theorem box36647_11_gram319_run40_eq : (box36647_11_gram319_run32.bind (run row36647Orientation.signs 8 0x216561949154615221a66194956491546452425121a6619495649154)) = box36647_11_gram319_run40 := by decide +kernel

private def box36647_11_gram319_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram319_run40.bind (run row36647Orientation.signs 6 0x216561949154615221a66194))).map Grid.toRows)
private def box36647_11_gram319_run48 : Option (Grid 11) := box36647_11_gram319_run48Rows.map Grid.ofRows
private theorem box36647_11_gram319_run48_eq : (box36647_11_gram319_run40.bind (run row36647Orientation.signs 6 0x216561949154615221a66194)) = box36647_11_gram319_run48 := by decide +kernel

private theorem box36647_11_gram319_run : box36647_11_gram315_right.bind (run row36647Orientation.signs 54 0x216561949154615221a66194956491546452425121a66194956491546452425121a66194956491546452425121a66194956491546452425121a6619495646452425121a66194915495646452425121a66194915495646452425121a6426561949154615242a621a5a2659564) = box36647_11_gram319_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x216561949154615221a66194956491546452425121a66194956491546452425121a66194956491546452425121a66194956491546452425121a6619495646452425121a66194915495646452425121a66194915495646452425121a6426561949154615242a621a5a2659564 box36647_11_gram319_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x216561949154615221a66194956491546452425121a66194956491546452425121a66194956491546452425121a66194956491546452425121a6619495646452425121a66194915495646452425121a66194915495646452425121a6 box36647_11_gram319_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x216561949154615221a66194956491546452425121a66194956491546452425121a66194956491546452425121a66194956491546452425121a6619495646452425121a66194915495646452 box36647_11_gram319_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x216561949154615221a66194956491546452425121a66194956491546452425121a66194956491546452425121a66194956491546452425121a66194 box36647_11_gram319_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x216561949154615221a66194956491546452425121a66194956491546452425121a661949564915464524251 box36647_11_gram319_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x216561949154615221a66194956491546452425121a6619495649154 box36647_11_gram319_run40_eq (box36647_11_gram319_run48_eq))))))

private def box36647_11_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram319_run48 0 0 4 5 (37184014893587) false).map Grid.toRows)
private def box36647_11_gram319_left : Option (Grid 11) := box36647_11_gram319_leftRows.map Grid.ofRows
private theorem box36647_11_gram319_left_eq : splitChild? row36647Orientation.signs box36647_11_gram319_run48 0 0 4 5 (37184014893587) false = box36647_11_gram319_left := by decide +kernel

private def box36647_11_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram319_run48 0 0 4 5 (37184014893587) true).map Grid.toRows)
private def box36647_11_gram319_right : Option (Grid 11) := box36647_11_gram319_rightRows.map Grid.ofRows
private theorem box36647_11_gram319_right_eq : splitChild? row36647Orientation.signs box36647_11_gram319_run48 0 0 4 5 (37184014893587) true = box36647_11_gram319_right := by decide +kernel

private def box36647_11_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram319_left.bind (run row36647Orientation.signs 6 0x526464526542426565424251))).map Grid.toRows)
private def box36647_11_gram320_run0 : Option (Grid 11) := box36647_11_gram320_run0Rows.map Grid.ofRows
private theorem box36647_11_gram320_run0_eq : (box36647_11_gram319_left.bind (run row36647Orientation.signs 6 0x526464526542426565424251)) = box36647_11_gram320_run0 := by decide +kernel

private theorem box36647_11_gram320_run : box36647_11_gram319_left.bind (run row36647Orientation.signs 6 0x526464526542426565424251) = box36647_11_gram320_run0 :=
  box36647_11_gram320_run0_eq

def box36647_11_gram320 : Tree 11 := .close 6 0x526464526542426565424251
private theorem box36647_11_gram320_checked : box36647_11_gram320.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram319_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram320_run (by decide +kernel)

private def box36647_11_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram319_right.bind (run row36647Orientation.signs 4 0x5264645265424251))).map Grid.toRows)
private def box36647_11_gram321_run0 : Option (Grid 11) := box36647_11_gram321_run0Rows.map Grid.ofRows
private theorem box36647_11_gram321_run0_eq : (box36647_11_gram319_right.bind (run row36647Orientation.signs 4 0x5264645265424251)) = box36647_11_gram321_run0 := by decide +kernel

private theorem box36647_11_gram321_run : box36647_11_gram319_right.bind (run row36647Orientation.signs 4 0x5264645265424251) = box36647_11_gram321_run0 :=
  box36647_11_gram321_run0_eq

def box36647_11_gram321 : Tree 11 := .close 4 0x5264645265424251
private theorem box36647_11_gram321_checked : box36647_11_gram321.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram319_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram321_run (by decide +kernel)

def box36647_11_gram319 : Tree 11 := .split 54 0x216561949154615221a66194956491546452425121a66194956491546452425121a66194956491546452425121a66194956491546452425121a6619495646452425121a66194915495646452425121a66194915495646452425121a6426561949154615242a621a5a2659564 4 5 (37184014893587) box36647_11_gram320 box36647_11_gram321
private theorem box36647_11_gram319_checked : box36647_11_gram319.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram315_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram319_run box36647_11_gram319_left_eq box36647_11_gram319_right_eq box36647_11_gram320_checked box36647_11_gram321_checked

def box36647_11_gram315 : Tree 11 := .split 3 0x6194915442a6 5 6 (124518222493661) box36647_11_gram316 box36647_11_gram319
theorem box36647_11_gram315_checked : box36647_11_gram315.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram273_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram315_run box36647_11_gram315_left_eq box36647_11_gram315_right_eq box36647_11_gram316_checked box36647_11_gram319_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
