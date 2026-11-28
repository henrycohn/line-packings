module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_15_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram272_left.bind (run row36647Orientation.signs 6 0x6152425121a6619491549564))).map Grid.toRows)
private def box36647_15_gram273_run0 : Option (Grid 11) := box36647_15_gram273_run0Rows.map Grid.ofRows
private theorem box36647_15_gram273_run0_eq : (box36647_15_gram272_left.bind (run row36647Orientation.signs 6 0x6152425121a6619491549564)) = box36647_15_gram273_run0 := by decide +kernel

private theorem box36647_15_gram273_run : box36647_15_gram272_left.bind (run row36647Orientation.signs 6 0x6152425121a6619491549564) = box36647_15_gram273_run0 :=
  box36647_15_gram273_run0_eq

private def box36647_15_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram273_run0 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram273_left : Option (Grid 11) := box36647_15_gram273_leftRows.map Grid.ofRows
private theorem box36647_15_gram273_left_eq : splitChild? row36647Orientation.signs box36647_15_gram273_run0 0 0 4 6 (-188816934543098) false = box36647_15_gram273_left := by decide +kernel

private def box36647_15_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram273_run0 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram273_right : Option (Grid 11) := box36647_15_gram273_rightRows.map Grid.ofRows
private theorem box36647_15_gram273_right_eq : splitChild? row36647Orientation.signs box36647_15_gram273_run0 0 0 4 6 (-188816934543098) true = box36647_15_gram273_right := by decide +kernel

private def box36647_15_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram273_left.bind (run row36647Orientation.signs 4 0x5021216586946154))).map Grid.toRows)
private def box36647_15_gram274_run0 : Option (Grid 11) := box36647_15_gram274_run0Rows.map Grid.ofRows
private theorem box36647_15_gram274_run0_eq : (box36647_15_gram273_left.bind (run row36647Orientation.signs 4 0x5021216586946154)) = box36647_15_gram274_run0 := by decide +kernel

private theorem box36647_15_gram274_run : box36647_15_gram273_left.bind (run row36647Orientation.signs 4 0x5021216586946154) = box36647_15_gram274_run0 :=
  box36647_15_gram274_run0_eq

private def box36647_15_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram274_run0 0 0 5 6 (90587810997658) false).map Grid.toRows)
private def box36647_15_gram274_left : Option (Grid 11) := box36647_15_gram274_leftRows.map Grid.ofRows
private theorem box36647_15_gram274_left_eq : splitChild? row36647Orientation.signs box36647_15_gram274_run0 0 0 5 6 (90587810997658) false = box36647_15_gram274_left := by decide +kernel

private def box36647_15_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram274_run0 0 0 5 6 (90587810997658) true).map Grid.toRows)
private def box36647_15_gram274_right : Option (Grid 11) := box36647_15_gram274_rightRows.map Grid.ofRows
private theorem box36647_15_gram274_right_eq : splitChild? row36647Orientation.signs box36647_15_gram274_run0 0 0 5 6 (90587810997658) true = box36647_15_gram274_right := by decide +kernel

private def box36647_15_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram274_left.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_15_gram275_run0 : Option (Grid 11) := box36647_15_gram275_run0Rows.map Grid.ofRows
private theorem box36647_15_gram275_run0_eq : (box36647_15_gram274_left.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_15_gram275_run0 := by decide +kernel

private theorem box36647_15_gram275_run : box36647_15_gram274_left.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_15_gram275_run0 :=
  box36647_15_gram275_run0_eq

private def box36647_15_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram275_run0 0 0 4 5 (59891209889708) false).map Grid.toRows)
private def box36647_15_gram275_left : Option (Grid 11) := box36647_15_gram275_leftRows.map Grid.ofRows
private theorem box36647_15_gram275_left_eq : splitChild? row36647Orientation.signs box36647_15_gram275_run0 0 0 4 5 (59891209889708) false = box36647_15_gram275_left := by decide +kernel

private def box36647_15_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram275_run0 0 0 4 5 (59891209889708) true).map Grid.toRows)
private def box36647_15_gram275_right : Option (Grid 11) := box36647_15_gram275_rightRows.map Grid.ofRows
private theorem box36647_15_gram275_right_eq : splitChild? row36647Orientation.signs box36647_15_gram275_run0 0 0 4 5 (59891209889708) true = box36647_15_gram275_right := by decide +kernel

private def box36647_15_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram275_left.bind (run row36647Orientation.signs 8 0x946595747451712070838742804172544072745171207083804181548742405185a682a681a686a4725450217495a4654265a1652165956461544251))).map Grid.toRows)
private def box36647_15_gram276_run0 : Option (Grid 11) := box36647_15_gram276_run0Rows.map Grid.ofRows
private theorem box36647_15_gram276_run0_eq : (box36647_15_gram275_left.bind (run row36647Orientation.signs 8 0x946595747451712070838742804172544072745171207083804181548742405185a682a681a686a4725450217495a4654265a1652165956461544251)) = box36647_15_gram276_run0 := by decide +kernel

private def box36647_15_gram276_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram276_run0.bind (run row36647Orientation.signs 8 0x946595747451712070838742804172544072745171207083804181548742405185a682a681a686a472545021))).map Grid.toRows)
private def box36647_15_gram276_run8 : Option (Grid 11) := box36647_15_gram276_run8Rows.map Grid.ofRows
private theorem box36647_15_gram276_run8_eq : (box36647_15_gram276_run0.bind (run row36647Orientation.signs 8 0x946595747451712070838742804172544072745171207083804181548742405185a682a681a686a472545021)) = box36647_15_gram276_run8 := by decide +kernel

private def box36647_15_gram276_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram276_run8.bind (run row36647Orientation.signs 8 0x94659574745171207083874280417254407274517120708380418154))).map Grid.toRows)
private def box36647_15_gram276_run16 : Option (Grid 11) := box36647_15_gram276_run16Rows.map Grid.ofRows
private theorem box36647_15_gram276_run16_eq : (box36647_15_gram276_run8.bind (run row36647Orientation.signs 8 0x94659574745171207083874280417254407274517120708380418154)) = box36647_15_gram276_run16 := by decide +kernel

private def box36647_15_gram276_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram276_run16.bind (run row36647Orientation.signs 6 0x946595747451712070838742))).map Grid.toRows)
private def box36647_15_gram276_run24 : Option (Grid 11) := box36647_15_gram276_run24Rows.map Grid.ofRows
private theorem box36647_15_gram276_run24_eq : (box36647_15_gram276_run16.bind (run row36647Orientation.signs 6 0x946595747451712070838742)) = box36647_15_gram276_run24 := by decide +kernel

private theorem box36647_15_gram276_run : box36647_15_gram275_left.bind (run row36647Orientation.signs 30 0x946595747451712070838742804172544072745171207083804181548742405185a682a681a686a4725450217495a4654265a1652165956461544251) = box36647_15_gram276_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x946595747451712070838742804172544072745171207083804181548742405185a682a681a686a4725450217495a4654265a1652165956461544251 box36647_15_gram276_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x946595747451712070838742804172544072745171207083804181548742405185a682a681a686a472545021 box36647_15_gram276_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x94659574745171207083874280417254407274517120708380418154 box36647_15_gram276_run16_eq (box36647_15_gram276_run24_eq)))

def box36647_15_gram276 : Tree 11 := .close 30 0x946595747451712070838742804172544072745171207083804181548742405185a682a681a686a4725450217495a4654265a1652165956461544251
private theorem box36647_15_gram276_checked : box36647_15_gram276.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram275_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram276_run (by decide +kernel)

private def box36647_15_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram275_right.bind (run row36647Orientation.signs 8 0x8041815485a686a472544051502142a681a67495a465a165216595646154))).map Grid.toRows)
private def box36647_15_gram277_run0 : Option (Grid 11) := box36647_15_gram277_run0Rows.map Grid.ofRows
private theorem box36647_15_gram277_run0_eq : (box36647_15_gram275_right.bind (run row36647Orientation.signs 8 0x8041815485a686a472544051502142a681a67495a465a165216595646154)) = box36647_15_gram277_run0 := by decide +kernel

private def box36647_15_gram277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram277_run0.bind (run row36647Orientation.signs 7 0x8041815485a686a4725440515021))).map Grid.toRows)
private def box36647_15_gram277_run8 : Option (Grid 11) := box36647_15_gram277_run8Rows.map Grid.ofRows
private theorem box36647_15_gram277_run8_eq : (box36647_15_gram277_run0.bind (run row36647Orientation.signs 7 0x8041815485a686a4725440515021)) = box36647_15_gram277_run8 := by decide +kernel

private theorem box36647_15_gram277_run : box36647_15_gram275_right.bind (run row36647Orientation.signs 15 0x8041815485a686a472544051502142a681a67495a465a165216595646154) = box36647_15_gram277_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x8041815485a686a472544051502142a681a67495a465a165216595646154 box36647_15_gram277_run0_eq (box36647_15_gram277_run8_eq)

private def box36647_15_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram277_run8 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram277_left : Option (Grid 11) := box36647_15_gram277_leftRows.map Grid.ofRows
private theorem box36647_15_gram277_left_eq : splitChild? row36647Orientation.signs box36647_15_gram277_run8 0 0 4 6 (-194956254764688) false = box36647_15_gram277_left := by decide +kernel

private def box36647_15_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram277_run8 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram277_right : Option (Grid 11) := box36647_15_gram277_rightRows.map Grid.ofRows
private theorem box36647_15_gram277_right_eq : splitChild? row36647Orientation.signs box36647_15_gram277_run8 0 0 4 6 (-194956254764688) true = box36647_15_gram277_right := by decide +kernel

private def box36647_15_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram277_left.bind (run row36647Orientation.signs 8 0x72107254715421547083874282a642a67495a4659564))).map Grid.toRows)
private def box36647_15_gram278_run0 : Option (Grid 11) := box36647_15_gram278_run0Rows.map Grid.ofRows
private theorem box36647_15_gram278_run0_eq : (box36647_15_gram277_left.bind (run row36647Orientation.signs 8 0x72107254715421547083874282a642a67495a4659564)) = box36647_15_gram278_run0 := by decide +kernel

private def box36647_15_gram278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram278_run0.bind (run row36647Orientation.signs 3 0x721072547154))).map Grid.toRows)
private def box36647_15_gram278_run8 : Option (Grid 11) := box36647_15_gram278_run8Rows.map Grid.ofRows
private theorem box36647_15_gram278_run8_eq : (box36647_15_gram278_run0.bind (run row36647Orientation.signs 3 0x721072547154)) = box36647_15_gram278_run8 := by decide +kernel

private theorem box36647_15_gram278_run : box36647_15_gram277_left.bind (run row36647Orientation.signs 11 0x72107254715421547083874282a642a67495a4659564) = box36647_15_gram278_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x72107254715421547083874282a642a67495a4659564 box36647_15_gram278_run0_eq (box36647_15_gram278_run8_eq)

def box36647_15_gram278 : Tree 11 := .close 11 0x72107254715421547083874282a642a67495a4659564
private theorem box36647_15_gram278_checked : box36647_15_gram278.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram277_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram278_run (by decide +kernel)

private def box36647_15_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram277_right.bind (run row36647Orientation.signs 8 0x7210725471547083874282a674959564))).map Grid.toRows)
private def box36647_15_gram279_run0 : Option (Grid 11) := box36647_15_gram279_run0Rows.map Grid.ofRows
private theorem box36647_15_gram279_run0_eq : (box36647_15_gram277_right.bind (run row36647Orientation.signs 8 0x7210725471547083874282a674959564)) = box36647_15_gram279_run0 := by decide +kernel

private theorem box36647_15_gram279_run : box36647_15_gram277_right.bind (run row36647Orientation.signs 8 0x7210725471547083874282a674959564) = box36647_15_gram279_run0 :=
  box36647_15_gram279_run0_eq

def box36647_15_gram279 : Tree 11 := .close 8 0x7210725471547083874282a674959564
private theorem box36647_15_gram279_checked : box36647_15_gram279.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram277_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram279_run (by decide +kernel)

def box36647_15_gram277 : Tree 11 := .split 15 0x8041815485a686a472544051502142a681a67495a465a165216595646154 4 6 (-194956254764688) box36647_15_gram278 box36647_15_gram279
private theorem box36647_15_gram277_checked : box36647_15_gram277.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram275_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram277_run box36647_15_gram277_left_eq box36647_15_gram277_right_eq box36647_15_gram278_checked box36647_15_gram279_checked

def box36647_15_gram275 : Tree 11 := .split 2 0xa2656152 4 5 (59891209889708) box36647_15_gram276 box36647_15_gram277
private theorem box36647_15_gram275_checked : box36647_15_gram275.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram274_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram275_run box36647_15_gram275_left_eq box36647_15_gram275_right_eq box36647_15_gram276_checked box36647_15_gram277_checked

private def box36647_15_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram274_right.bind (run row36647Orientation.signs 7 0x81a6a265a16561546152a0525061))).map Grid.toRows)
private def box36647_15_gram280_run0 : Option (Grid 11) := box36647_15_gram280_run0Rows.map Grid.ofRows
private theorem box36647_15_gram280_run0_eq : (box36647_15_gram274_right.bind (run row36647Orientation.signs 7 0x81a6a265a16561546152a0525061)) = box36647_15_gram280_run0 := by decide +kernel

private theorem box36647_15_gram280_run : box36647_15_gram274_right.bind (run row36647Orientation.signs 7 0x81a6a265a16561546152a0525061) = box36647_15_gram280_run0 :=
  box36647_15_gram280_run0_eq

private def box36647_15_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram280_run0 0 0 4 5 (59891209889708) false).map Grid.toRows)
private def box36647_15_gram280_left : Option (Grid 11) := box36647_15_gram280_leftRows.map Grid.ofRows
private theorem box36647_15_gram280_left_eq : splitChild? row36647Orientation.signs box36647_15_gram280_run0 0 0 4 5 (59891209889708) false = box36647_15_gram280_left := by decide +kernel

private def box36647_15_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram280_run0 0 0 4 5 (59891209889708) true).map Grid.toRows)
private def box36647_15_gram280_right : Option (Grid 11) := box36647_15_gram280_rightRows.map Grid.ofRows
private theorem box36647_15_gram280_right_eq : splitChild? row36647Orientation.signs box36647_15_gram280_run0 0 0 4 5 (59891209889708) true = box36647_15_gram280_right := by decide +kernel

private def box36647_15_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram280_left.bind (run row36647Orientation.signs 8 0x804181544051502185a686a4215442a6a465))).map Grid.toRows)
private def box36647_15_gram281_run0 : Option (Grid 11) := box36647_15_gram281_run0Rows.map Grid.ofRows
private theorem box36647_15_gram281_run0_eq : (box36647_15_gram280_left.bind (run row36647Orientation.signs 8 0x804181544051502185a686a4215442a6a465)) = box36647_15_gram281_run0 := by decide +kernel

private def box36647_15_gram281_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram281_run0.bind (run row36647Orientation.signs 1 0x8041))).map Grid.toRows)
private def box36647_15_gram281_run8 : Option (Grid 11) := box36647_15_gram281_run8Rows.map Grid.ofRows
private theorem box36647_15_gram281_run8_eq : (box36647_15_gram281_run0.bind (run row36647Orientation.signs 1 0x8041)) = box36647_15_gram281_run8 := by decide +kernel

private theorem box36647_15_gram281_run : box36647_15_gram280_left.bind (run row36647Orientation.signs 9 0x804181544051502185a686a4215442a6a465) = box36647_15_gram281_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x804181544051502185a686a4215442a6a465 box36647_15_gram281_run0_eq (box36647_15_gram281_run8_eq)

private def box36647_15_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram281_run8 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram281_left : Option (Grid 11) := box36647_15_gram281_leftRows.map Grid.ofRows
private theorem box36647_15_gram281_left_eq : splitChild? row36647Orientation.signs box36647_15_gram281_run8 0 0 4 6 (-194956254764688) false = box36647_15_gram281_left := by decide +kernel

private def box36647_15_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram281_run8 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram281_right : Option (Grid 11) := box36647_15_gram281_rightRows.map Grid.ofRows
private theorem box36647_15_gram281_right_eq : splitChild? row36647Orientation.signs box36647_15_gram281_run8 0 0 4 6 (-194956254764688) true = box36647_15_gram281_right := by decide +kernel

private def box36647_15_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram281_left.bind (run row36647Orientation.signs 8 0x721072a571547083a742874282a642a67495a4659564))).map Grid.toRows)
private def box36647_15_gram282_run0 : Option (Grid 11) := box36647_15_gram282_run0Rows.map Grid.ofRows
private theorem box36647_15_gram282_run0_eq : (box36647_15_gram281_left.bind (run row36647Orientation.signs 8 0x721072a571547083a742874282a642a67495a4659564)) = box36647_15_gram282_run0 := by decide +kernel

private def box36647_15_gram282_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram282_run0.bind (run row36647Orientation.signs 3 0x721072a57154))).map Grid.toRows)
private def box36647_15_gram282_run8 : Option (Grid 11) := box36647_15_gram282_run8Rows.map Grid.ofRows
private theorem box36647_15_gram282_run8_eq : (box36647_15_gram282_run0.bind (run row36647Orientation.signs 3 0x721072a57154)) = box36647_15_gram282_run8 := by decide +kernel

private theorem box36647_15_gram282_run : box36647_15_gram281_left.bind (run row36647Orientation.signs 11 0x721072a571547083a742874282a642a67495a4659564) = box36647_15_gram282_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x721072a571547083a742874282a642a67495a4659564 box36647_15_gram282_run0_eq (box36647_15_gram282_run8_eq)

def box36647_15_gram282 : Tree 11 := .close 11 0x721072a571547083a742874282a642a67495a4659564
private theorem box36647_15_gram282_checked : box36647_15_gram282.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram281_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram282_run (by decide +kernel)

private def box36647_15_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram281_right.bind (run row36647Orientation.signs 8 0x7210725471547083874282a674959564))).map Grid.toRows)
private def box36647_15_gram283_run0 : Option (Grid 11) := box36647_15_gram283_run0Rows.map Grid.ofRows
private theorem box36647_15_gram283_run0_eq : (box36647_15_gram281_right.bind (run row36647Orientation.signs 8 0x7210725471547083874282a674959564)) = box36647_15_gram283_run0 := by decide +kernel

private theorem box36647_15_gram283_run : box36647_15_gram281_right.bind (run row36647Orientation.signs 8 0x7210725471547083874282a674959564) = box36647_15_gram283_run0 :=
  box36647_15_gram283_run0_eq

def box36647_15_gram283 : Tree 11 := .close 8 0x7210725471547083874282a674959564
private theorem box36647_15_gram283_checked : box36647_15_gram283.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram281_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram283_run (by decide +kernel)

def box36647_15_gram281 : Tree 11 := .split 9 0x804181544051502185a686a4215442a6a465 4 6 (-194956254764688) box36647_15_gram282 box36647_15_gram283
private theorem box36647_15_gram281_checked : box36647_15_gram281.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram280_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram281_run box36647_15_gram281_left_eq box36647_15_gram281_right_eq box36647_15_gram282_checked box36647_15_gram283_checked

private def box36647_15_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram280_right.bind (run row36647Orientation.signs 8 0x7083a4526052874250618041502172a5815421546052a791a9614051502185a682a642a686a47654915471542154a45242a67495a465a165a964956461544251))).map Grid.toRows)
private def box36647_15_gram284_run0 : Option (Grid 11) := box36647_15_gram284_run0Rows.map Grid.ofRows
private theorem box36647_15_gram284_run0_eq : (box36647_15_gram280_right.bind (run row36647Orientation.signs 8 0x7083a4526052874250618041502172a5815421546052a791a9614051502185a682a642a686a47654915471542154a45242a67495a465a165a964956461544251)) = box36647_15_gram284_run0 := by decide +kernel

private def box36647_15_gram284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram284_run0.bind (run row36647Orientation.signs 8 0x7083a4526052874250618041502172a5815421546052a791a9614051502185a682a642a686a47654915471542154a452))).map Grid.toRows)
private def box36647_15_gram284_run8 : Option (Grid 11) := box36647_15_gram284_run8Rows.map Grid.ofRows
private theorem box36647_15_gram284_run8_eq : (box36647_15_gram284_run0.bind (run row36647Orientation.signs 8 0x7083a4526052874250618041502172a5815421546052a791a9614051502185a682a642a686a47654915471542154a452)) = box36647_15_gram284_run8 := by decide +kernel

private def box36647_15_gram284_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram284_run8.bind (run row36647Orientation.signs 8 0x7083a4526052874250618041502172a5815421546052a791a9614051502185a6))).map Grid.toRows)
private def box36647_15_gram284_run16 : Option (Grid 11) := box36647_15_gram284_run16Rows.map Grid.ofRows
private theorem box36647_15_gram284_run16_eq : (box36647_15_gram284_run8.bind (run row36647Orientation.signs 8 0x7083a4526052874250618041502172a5815421546052a791a9614051502185a6)) = box36647_15_gram284_run16 := by decide +kernel

private def box36647_15_gram284_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram284_run16.bind (run row36647Orientation.signs 8 0x7083a4526052874250618041502172a5))).map Grid.toRows)
private def box36647_15_gram284_run24 : Option (Grid 11) := box36647_15_gram284_run24Rows.map Grid.ofRows
private theorem box36647_15_gram284_run24_eq : (box36647_15_gram284_run16.bind (run row36647Orientation.signs 8 0x7083a4526052874250618041502172a5)) = box36647_15_gram284_run24 := by decide +kernel

private theorem box36647_15_gram284_run : box36647_15_gram280_right.bind (run row36647Orientation.signs 32 0x7083a4526052874250618041502172a5815421546052a791a9614051502185a682a642a686a47654915471542154a45242a67495a465a165a964956461544251) = box36647_15_gram284_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x7083a4526052874250618041502172a5815421546052a791a9614051502185a682a642a686a47654915471542154a45242a67495a465a165a964956461544251 box36647_15_gram284_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x7083a4526052874250618041502172a5815421546052a791a9614051502185a682a642a686a47654915471542154a452 box36647_15_gram284_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x7083a4526052874250618041502172a5815421546052a791a9614051502185a6 box36647_15_gram284_run16_eq (box36647_15_gram284_run24_eq)))

private def box36647_15_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram284_run24 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram284_left : Option (Grid 11) := box36647_15_gram284_leftRows.map Grid.ofRows
private theorem box36647_15_gram284_left_eq : splitChild? row36647Orientation.signs box36647_15_gram284_run24 0 0 4 6 (-194956254764688) false = box36647_15_gram284_left := by decide +kernel

private def box36647_15_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram284_run24 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram284_right : Option (Grid 11) := box36647_15_gram284_rightRows.map Grid.ofRows
private theorem box36647_15_gram284_right_eq : splitChild? row36647Orientation.signs box36647_15_gram284_run24 0 0 4 6 (-194956254764688) true = box36647_15_gram284_right := by decide +kernel

private def box36647_15_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram284_left.bind (run row36647Orientation.signs 8 0x721072a571547083a742874242a6749595647120))).map Grid.toRows)
private def box36647_15_gram285_run0 : Option (Grid 11) := box36647_15_gram285_run0Rows.map Grid.ofRows
private theorem box36647_15_gram285_run0_eq : (box36647_15_gram284_left.bind (run row36647Orientation.signs 8 0x721072a571547083a742874242a6749595647120)) = box36647_15_gram285_run0 := by decide +kernel

private def box36647_15_gram285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram285_run0.bind (run row36647Orientation.signs 2 0x721072a5))).map Grid.toRows)
private def box36647_15_gram285_run8 : Option (Grid 11) := box36647_15_gram285_run8Rows.map Grid.ofRows
private theorem box36647_15_gram285_run8_eq : (box36647_15_gram285_run0.bind (run row36647Orientation.signs 2 0x721072a5)) = box36647_15_gram285_run8 := by decide +kernel

private theorem box36647_15_gram285_run : box36647_15_gram284_left.bind (run row36647Orientation.signs 10 0x721072a571547083a742874242a6749595647120) = box36647_15_gram285_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x721072a571547083a742874242a6749595647120 box36647_15_gram285_run0_eq (box36647_15_gram285_run8_eq)

def box36647_15_gram285 : Tree 11 := .close 10 0x721072a571547083a742874242a6749595647120
private theorem box36647_15_gram285_checked : box36647_15_gram285.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram284_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram285_run (by decide +kernel)

private def box36647_15_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram284_right.bind (run row36647Orientation.signs 8 0x40a8a075a76576548054708380734072a452874270618041a021502181a985a642a621a672a574957195a16586a4a964986495646154a791769140517120))).map Grid.toRows)
private def box36647_15_gram286_run0 : Option (Grid 11) := box36647_15_gram286_run0Rows.map Grid.ofRows
private theorem box36647_15_gram286_run0_eq : (box36647_15_gram284_right.bind (run row36647Orientation.signs 8 0x40a8a075a76576548054708380734072a452874270618041a021502181a985a642a621a672a574957195a16586a4a964986495646154a791769140517120)) = box36647_15_gram286_run0 := by decide +kernel

private def box36647_15_gram286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram286_run0.bind (run row36647Orientation.signs 8 0x40a8a075a76576548054708380734072a452874270618041a021502181a985a642a621a672a574957195a16586a4))).map Grid.toRows)
private def box36647_15_gram286_run8 : Option (Grid 11) := box36647_15_gram286_run8Rows.map Grid.ofRows
private theorem box36647_15_gram286_run8_eq : (box36647_15_gram286_run0.bind (run row36647Orientation.signs 8 0x40a8a075a76576548054708380734072a452874270618041a021502181a985a642a621a672a574957195a16586a4)) = box36647_15_gram286_run8 := by decide +kernel

private def box36647_15_gram286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram286_run8.bind (run row36647Orientation.signs 8 0x40a8a075a76576548054708380734072a452874270618041a021502181a9))).map Grid.toRows)
private def box36647_15_gram286_run16 : Option (Grid 11) := box36647_15_gram286_run16Rows.map Grid.ofRows
private theorem box36647_15_gram286_run16_eq : (box36647_15_gram286_run8.bind (run row36647Orientation.signs 8 0x40a8a075a76576548054708380734072a452874270618041a021502181a9)) = box36647_15_gram286_run16 := by decide +kernel

private def box36647_15_gram286_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram286_run16.bind (run row36647Orientation.signs 7 0x40a8a075a7657654805470838073))).map Grid.toRows)
private def box36647_15_gram286_run24 : Option (Grid 11) := box36647_15_gram286_run24Rows.map Grid.ofRows
private theorem box36647_15_gram286_run24_eq : (box36647_15_gram286_run16.bind (run row36647Orientation.signs 7 0x40a8a075a7657654805470838073)) = box36647_15_gram286_run24 := by decide +kernel

private theorem box36647_15_gram286_run : box36647_15_gram284_right.bind (run row36647Orientation.signs 31 0x40a8a075a76576548054708380734072a452874270618041a021502181a985a642a621a672a574957195a16586a4a964986495646154a791769140517120) = box36647_15_gram286_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x40a8a075a76576548054708380734072a452874270618041a021502181a985a642a621a672a574957195a16586a4a964986495646154a791769140517120 box36647_15_gram286_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x40a8a075a76576548054708380734072a452874270618041a021502181a985a642a621a672a574957195a16586a4 box36647_15_gram286_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x40a8a075a76576548054708380734072a452874270618041a021502181a9 box36647_15_gram286_run16_eq (box36647_15_gram286_run24_eq)))

def box36647_15_gram286 : Tree 11 := .close 31 0x40a8a075a76576548054708380734072a452874270618041a021502181a985a642a621a672a574957195a16586a4a964986495646154a791769140517120
private theorem box36647_15_gram286_checked : box36647_15_gram286.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram284_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram286_run (by decide +kernel)

def box36647_15_gram284 : Tree 11 := .split 32 0x7083a4526052874250618041502172a5815421546052a791a9614051502185a682a642a686a47654915471542154a45242a67495a465a165a964956461544251 4 6 (-194956254764688) box36647_15_gram285 box36647_15_gram286
private theorem box36647_15_gram284_checked : box36647_15_gram284.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram280_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram284_run box36647_15_gram284_left_eq box36647_15_gram284_right_eq box36647_15_gram285_checked box36647_15_gram286_checked

def box36647_15_gram280 : Tree 11 := .split 7 0x81a6a265a16561546152a0525061 4 5 (59891209889708) box36647_15_gram281 box36647_15_gram284
private theorem box36647_15_gram280_checked : box36647_15_gram280.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram274_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram280_run box36647_15_gram280_left_eq box36647_15_gram280_right_eq box36647_15_gram281_checked box36647_15_gram284_checked

def box36647_15_gram274 : Tree 11 := .split 4 0x5021216586946154 5 6 (90587810997658) box36647_15_gram275 box36647_15_gram280
private theorem box36647_15_gram274_checked : box36647_15_gram274.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram273_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram274_run box36647_15_gram274_left_eq box36647_15_gram274_right_eq box36647_15_gram275_checked box36647_15_gram280_checked

private def box36647_15_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram273_right.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_15_gram287_run0 : Option (Grid 11) := box36647_15_gram287_run0Rows.map Grid.ofRows
private theorem box36647_15_gram287_run0_eq : (box36647_15_gram273_right.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_15_gram287_run0 := by decide +kernel

private theorem box36647_15_gram287_run : box36647_15_gram273_right.bind (run row36647Orientation.signs 1 0x42a6) = box36647_15_gram287_run0 :=
  box36647_15_gram287_run0_eq

private def box36647_15_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram287_run0 0 0 5 6 (90587810997658) false).map Grid.toRows)
private def box36647_15_gram287_left : Option (Grid 11) := box36647_15_gram287_leftRows.map Grid.ofRows
private theorem box36647_15_gram287_left_eq : splitChild? row36647Orientation.signs box36647_15_gram287_run0 0 0 5 6 (90587810997658) false = box36647_15_gram287_left := by decide +kernel

private def box36647_15_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram287_run0 0 0 5 6 (90587810997658) true).map Grid.toRows)
private def box36647_15_gram287_right : Option (Grid 11) := box36647_15_gram287_rightRows.map Grid.ofRows
private theorem box36647_15_gram287_right_eq : splitChild? row36647Orientation.signs box36647_15_gram287_run0 0 0 5 6 (90587810997658) true = box36647_15_gram287_right := by decide +kernel

private def box36647_15_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram287_left.bind (run row36647Orientation.signs 8 0x7254749272547492725474927254749298647254804182a681a686a49254405150217495a465a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_15_gram288_run0 : Option (Grid 11) := box36647_15_gram288_run0Rows.map Grid.ofRows
private theorem box36647_15_gram288_run0_eq : (box36647_15_gram287_left.bind (run row36647Orientation.signs 8 0x7254749272547492725474927254749298647254804182a681a686a49254405150217495a465a2654265a1652165956461546152)) = box36647_15_gram288_run0 := by decide +kernel

private def box36647_15_gram288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram288_run0.bind (run row36647Orientation.signs 8 0x7254749272547492725474927254749298647254804182a681a686a49254405150217495))).map Grid.toRows)
private def box36647_15_gram288_run8 : Option (Grid 11) := box36647_15_gram288_run8Rows.map Grid.ofRows
private theorem box36647_15_gram288_run8_eq : (box36647_15_gram288_run0.bind (run row36647Orientation.signs 8 0x7254749272547492725474927254749298647254804182a681a686a49254405150217495)) = box36647_15_gram288_run8 := by decide +kernel

private def box36647_15_gram288_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram288_run8.bind (run row36647Orientation.signs 8 0x7254749272547492725474927254749298647254))).map Grid.toRows)
private def box36647_15_gram288_run16 : Option (Grid 11) := box36647_15_gram288_run16Rows.map Grid.ofRows
private theorem box36647_15_gram288_run16_eq : (box36647_15_gram288_run8.bind (run row36647Orientation.signs 8 0x7254749272547492725474927254749298647254)) = box36647_15_gram288_run16 := by decide +kernel

private def box36647_15_gram288_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram288_run16.bind (run row36647Orientation.signs 2 0x72547492))).map Grid.toRows)
private def box36647_15_gram288_run24 : Option (Grid 11) := box36647_15_gram288_run24Rows.map Grid.ofRows
private theorem box36647_15_gram288_run24_eq : (box36647_15_gram288_run16.bind (run row36647Orientation.signs 2 0x72547492)) = box36647_15_gram288_run24 := by decide +kernel

private theorem box36647_15_gram288_run : box36647_15_gram287_left.bind (run row36647Orientation.signs 26 0x7254749272547492725474927254749298647254804182a681a686a49254405150217495a465a2654265a1652165956461546152) = box36647_15_gram288_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x7254749272547492725474927254749298647254804182a681a686a49254405150217495a465a2654265a1652165956461546152 box36647_15_gram288_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x7254749272547492725474927254749298647254804182a681a686a49254405150217495 box36647_15_gram288_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x7254749272547492725474927254749298647254 box36647_15_gram288_run16_eq (box36647_15_gram288_run24_eq)))

private def box36647_15_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram288_run24 0 0 4 5 (59891209889708) false).map Grid.toRows)
private def box36647_15_gram288_left : Option (Grid 11) := box36647_15_gram288_leftRows.map Grid.ofRows
private theorem box36647_15_gram288_left_eq : splitChild? row36647Orientation.signs box36647_15_gram288_run24 0 0 4 5 (59891209889708) false = box36647_15_gram288_left := by decide +kernel

private def box36647_15_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram288_run24 0 0 4 5 (59891209889708) true).map Grid.toRows)
private def box36647_15_gram288_right : Option (Grid 11) := box36647_15_gram288_rightRows.map Grid.ofRows
private theorem box36647_15_gram288_right_eq : splitChild? row36647Orientation.signs box36647_15_gram288_run24 0 0 4 5 (59891209889708) true = box36647_15_gram288_right := by decide +kernel

private def box36647_15_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram288_left.bind (run row36647Orientation.signs 8 0x607576945074708380737492807260528742745170215021712082a9a964986492547254715421547054708382737492a4528742405180415021327081a67495a4654265a165216586a4956492547254615470837492a452874242514051))).map Grid.toRows)
private def box36647_15_gram289_run0 : Option (Grid 11) := box36647_15_gram289_run0Rows.map Grid.ofRows
private theorem box36647_15_gram289_run0_eq : (box36647_15_gram288_left.bind (run row36647Orientation.signs 8 0x607576945074708380737492807260528742745170215021712082a9a964986492547254715421547054708382737492a4528742405180415021327081a67495a4654265a165216586a4956492547254615470837492a452874242514051)) = box36647_15_gram289_run0 := by decide +kernel

private def box36647_15_gram289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram289_run0.bind (run row36647Orientation.signs 8 0x607576945074708380737492807260528742745170215021712082a9a964986492547254715421547054708382737492a4528742405180415021327081a67495a4654265a165216586a495649254))).map Grid.toRows)
private def box36647_15_gram289_run8 : Option (Grid 11) := box36647_15_gram289_run8Rows.map Grid.ofRows
private theorem box36647_15_gram289_run8_eq : (box36647_15_gram289_run0.bind (run row36647Orientation.signs 8 0x607576945074708380737492807260528742745170215021712082a9a964986492547254715421547054708382737492a4528742405180415021327081a67495a4654265a165216586a495649254)) = box36647_15_gram289_run8 := by decide +kernel

private def box36647_15_gram289_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram289_run8.bind (run row36647Orientation.signs 8 0x607576945074708380737492807260528742745170215021712082a9a964986492547254715421547054708382737492a4528742405180415021327081a6))).map Grid.toRows)
private def box36647_15_gram289_run16 : Option (Grid 11) := box36647_15_gram289_run16Rows.map Grid.ofRows
private theorem box36647_15_gram289_run16_eq : (box36647_15_gram289_run8.bind (run row36647Orientation.signs 8 0x607576945074708380737492807260528742745170215021712082a9a964986492547254715421547054708382737492a4528742405180415021327081a6)) = box36647_15_gram289_run16 := by decide +kernel

private def box36647_15_gram289_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram289_run16.bind (run row36647Orientation.signs 8 0x607576945074708380737492807260528742745170215021712082a9a96498649254725471542154705470838273))).map Grid.toRows)
private def box36647_15_gram289_run24 : Option (Grid 11) := box36647_15_gram289_run24Rows.map Grid.ofRows
private theorem box36647_15_gram289_run24_eq : (box36647_15_gram289_run16.bind (run row36647Orientation.signs 8 0x607576945074708380737492807260528742745170215021712082a9a96498649254725471542154705470838273)) = box36647_15_gram289_run24 := by decide +kernel

private def box36647_15_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram289_run24.bind (run row36647Orientation.signs 8 0x607576945074708380737492807260528742745170215021712082a9a964))).map Grid.toRows)
private def box36647_15_gram289_run32 : Option (Grid 11) := box36647_15_gram289_run32Rows.map Grid.ofRows
private theorem box36647_15_gram289_run32_eq : (box36647_15_gram289_run24.bind (run row36647Orientation.signs 8 0x607576945074708380737492807260528742745170215021712082a9a964)) = box36647_15_gram289_run32 := by decide +kernel

private def box36647_15_gram289_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram289_run32.bind (run row36647Orientation.signs 7 0x6075769450747083807374928072))).map Grid.toRows)
private def box36647_15_gram289_run40 : Option (Grid 11) := box36647_15_gram289_run40Rows.map Grid.ofRows
private theorem box36647_15_gram289_run40_eq : (box36647_15_gram289_run32.bind (run row36647Orientation.signs 7 0x6075769450747083807374928072)) = box36647_15_gram289_run40 := by decide +kernel

private theorem box36647_15_gram289_run : box36647_15_gram288_left.bind (run row36647Orientation.signs 47 0x607576945074708380737492807260528742745170215021712082a9a964986492547254715421547054708382737492a4528742405180415021327081a67495a4654265a165216586a4956492547254615470837492a452874242514051) = box36647_15_gram289_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x607576945074708380737492807260528742745170215021712082a9a964986492547254715421547054708382737492a4528742405180415021327081a67495a4654265a165216586a4956492547254615470837492a452874242514051 box36647_15_gram289_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x607576945074708380737492807260528742745170215021712082a9a964986492547254715421547054708382737492a4528742405180415021327081a67495a4654265a165216586a495649254 box36647_15_gram289_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x607576945074708380737492807260528742745170215021712082a9a964986492547254715421547054708382737492a4528742405180415021327081a6 box36647_15_gram289_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x607576945074708380737492807260528742745170215021712082a9a96498649254725471542154705470838273 box36647_15_gram289_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x607576945074708380737492807260528742745170215021712082a9a964 box36647_15_gram289_run32_eq (box36647_15_gram289_run40_eq)))))

def box36647_15_gram289 : Tree 11 := .close 47 0x607576945074708380737492807260528742745170215021712082a9a964986492547254715421547054708382737492a4528742405180415021327081a67495a4654265a165216586a4956492547254615470837492a452874242514051
private theorem box36647_15_gram289_checked : box36647_15_gram289.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram288_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram289_run (by decide +kernel)

private def box36647_15_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram288_right.bind (run row36647Orientation.signs 8 0xa075a7657694a084765470838073749280724072a052a742874274514051804170215021712082a981a9a9649864925472549154715421547054708382737492a4528742405180415021327082a981a67495a4654265a165216586a4a964956492547254615470837492a45287424251))).map Grid.toRows)
private def box36647_15_gram290_run0 : Option (Grid 11) := box36647_15_gram290_run0Rows.map Grid.ofRows
private theorem box36647_15_gram290_run0_eq : (box36647_15_gram288_right.bind (run row36647Orientation.signs 8 0xa075a7657694a084765470838073749280724072a052a742874274514051804170215021712082a981a9a9649864925472549154715421547054708382737492a4528742405180415021327082a981a67495a4654265a165216586a4a964956492547254615470837492a45287424251)) = box36647_15_gram290_run0 := by decide +kernel

private def box36647_15_gram290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram290_run0.bind (run row36647Orientation.signs 8 0xa075a7657694a084765470838073749280724072a052a742874274514051804170215021712082a981a9a9649864925472549154715421547054708382737492a4528742405180415021327082a981a67495a4654265a165216586a4a9649564))).map Grid.toRows)
private def box36647_15_gram290_run8 : Option (Grid 11) := box36647_15_gram290_run8Rows.map Grid.ofRows
private theorem box36647_15_gram290_run8_eq : (box36647_15_gram290_run0.bind (run row36647Orientation.signs 8 0xa075a7657694a084765470838073749280724072a052a742874274514051804170215021712082a981a9a9649864925472549154715421547054708382737492a4528742405180415021327082a981a67495a4654265a165216586a4a9649564)) = box36647_15_gram290_run8 := by decide +kernel

private def box36647_15_gram290_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram290_run8.bind (run row36647Orientation.signs 8 0xa075a7657694a084765470838073749280724072a052a742874274514051804170215021712082a981a9a9649864925472549154715421547054708382737492a4528742405180415021327082a981a6))).map Grid.toRows)
private def box36647_15_gram290_run16 : Option (Grid 11) := box36647_15_gram290_run16Rows.map Grid.ofRows
private theorem box36647_15_gram290_run16_eq : (box36647_15_gram290_run8.bind (run row36647Orientation.signs 8 0xa075a7657694a084765470838073749280724072a052a742874274514051804170215021712082a981a9a9649864925472549154715421547054708382737492a4528742405180415021327082a981a6)) = box36647_15_gram290_run16 := by decide +kernel

private def box36647_15_gram290_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram290_run16.bind (run row36647Orientation.signs 8 0xa075a7657694a084765470838073749280724072a052a742874274514051804170215021712082a981a9a9649864925472549154715421547054708382737492))).map Grid.toRows)
private def box36647_15_gram290_run24 : Option (Grid 11) := box36647_15_gram290_run24Rows.map Grid.ofRows
private theorem box36647_15_gram290_run24_eq : (box36647_15_gram290_run16.bind (run row36647Orientation.signs 8 0xa075a7657694a084765470838073749280724072a052a742874274514051804170215021712082a981a9a9649864925472549154715421547054708382737492)) = box36647_15_gram290_run24 := by decide +kernel

private def box36647_15_gram290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram290_run24.bind (run row36647Orientation.signs 8 0xa075a7657694a084765470838073749280724072a052a742874274514051804170215021712082a981a9a96498649254))).map Grid.toRows)
private def box36647_15_gram290_run32 : Option (Grid 11) := box36647_15_gram290_run32Rows.map Grid.ofRows
private theorem box36647_15_gram290_run32_eq : (box36647_15_gram290_run24.bind (run row36647Orientation.signs 8 0xa075a7657694a084765470838073749280724072a052a742874274514051804170215021712082a981a9a96498649254)) = box36647_15_gram290_run32 := by decide +kernel

private def box36647_15_gram290_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram290_run32.bind (run row36647Orientation.signs 8 0xa075a7657694a084765470838073749280724072a052a7428742745140518041))).map Grid.toRows)
private def box36647_15_gram290_run40 : Option (Grid 11) := box36647_15_gram290_run40Rows.map Grid.ofRows
private theorem box36647_15_gram290_run40_eq : (box36647_15_gram290_run32.bind (run row36647Orientation.signs 8 0xa075a7657694a084765470838073749280724072a052a7428742745140518041)) = box36647_15_gram290_run40 := by decide +kernel

private def box36647_15_gram290_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram290_run40.bind (run row36647Orientation.signs 8 0xa075a7657694a0847654708380737492))).map Grid.toRows)
private def box36647_15_gram290_run48 : Option (Grid 11) := box36647_15_gram290_run48Rows.map Grid.ofRows
private theorem box36647_15_gram290_run48_eq : (box36647_15_gram290_run40.bind (run row36647Orientation.signs 8 0xa075a7657694a0847654708380737492)) = box36647_15_gram290_run48 := by decide +kernel

private theorem box36647_15_gram290_run : box36647_15_gram288_right.bind (run row36647Orientation.signs 56 0xa075a7657694a084765470838073749280724072a052a742874274514051804170215021712082a981a9a9649864925472549154715421547054708382737492a4528742405180415021327082a981a67495a4654265a165216586a4a964956492547254615470837492a45287424251) = box36647_15_gram290_run48 :=
  run_from_eq row36647Orientation.signs 8 48 0xa075a7657694a084765470838073749280724072a052a742874274514051804170215021712082a981a9a9649864925472549154715421547054708382737492a4528742405180415021327082a981a67495a4654265a165216586a4a964956492547254615470837492a45287424251 box36647_15_gram290_run0_eq (run_from_eq row36647Orientation.signs 8 40 0xa075a7657694a084765470838073749280724072a052a742874274514051804170215021712082a981a9a9649864925472549154715421547054708382737492a4528742405180415021327082a981a67495a4654265a165216586a4a9649564 box36647_15_gram290_run8_eq (run_from_eq row36647Orientation.signs 8 32 0xa075a7657694a084765470838073749280724072a052a742874274514051804170215021712082a981a9a9649864925472549154715421547054708382737492a4528742405180415021327082a981a6 box36647_15_gram290_run16_eq (run_from_eq row36647Orientation.signs 8 24 0xa075a7657694a084765470838073749280724072a052a742874274514051804170215021712082a981a9a9649864925472549154715421547054708382737492 box36647_15_gram290_run24_eq (run_from_eq row36647Orientation.signs 8 16 0xa075a7657694a084765470838073749280724072a052a742874274514051804170215021712082a981a9a96498649254 box36647_15_gram290_run32_eq (run_from_eq row36647Orientation.signs 8 8 0xa075a7657694a084765470838073749280724072a052a7428742745140518041 box36647_15_gram290_run40_eq (box36647_15_gram290_run48_eq))))))

def box36647_15_gram290 : Tree 11 := .close 56 0xa075a7657694a084765470838073749280724072a052a742874274514051804170215021712082a981a9a9649864925472549154715421547054708382737492a4528742405180415021327082a981a67495a4654265a165216586a4a964956492547254615470837492a45287424251
private theorem box36647_15_gram290_checked : box36647_15_gram290.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram288_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram290_run (by decide +kernel)

def box36647_15_gram288 : Tree 11 := .split 26 0x7254749272547492725474927254749298647254804182a681a686a49254405150217495a465a2654265a1652165956461546152 4 5 (59891209889708) box36647_15_gram289 box36647_15_gram290
private theorem box36647_15_gram288_checked : box36647_15_gram288.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram287_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram288_run box36647_15_gram288_left_eq box36647_15_gram288_right_eq box36647_15_gram289_checked box36647_15_gram290_checked

private def box36647_15_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram287_right.bind (run row36647Orientation.signs 8 0x1076607571657065769476547083807374926072605287427061765174518041504171207694725471547083749240728742706174518041712092547254715470834072874274518041712070837492407287427061804172547154708374924072605287425061804182a981a942a6a96498647654725470837492a4526052874240518041502192547254215474924051502182a981a942a686a4a96498649254725421547492a45242a686a4925472547492a45282a642a692547254a45242a69154a45242a67495a465a265a165956461546152))).map Grid.toRows)
private def box36647_15_gram291_run0 : Option (Grid 11) := box36647_15_gram291_run0Rows.map Grid.ofRows
private theorem box36647_15_gram291_run0_eq : (box36647_15_gram287_right.bind (run row36647Orientation.signs 8 0x1076607571657065769476547083807374926072605287427061765174518041504171207694725471547083749240728742706174518041712092547254715470834072874274518041712070837492407287427061804172547154708374924072605287425061804182a981a942a6a96498647654725470837492a4526052874240518041502192547254215474924051502182a981a942a686a4a96498649254725421547492a45242a686a4925472547492a45282a642a692547254a45242a69154a45242a67495a465a265a165956461546152)) = box36647_15_gram291_run0 := by decide +kernel

private def box36647_15_gram291_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram291_run0.bind (run row36647Orientation.signs 8 0x1076607571657065769476547083807374926072605287427061765174518041504171207694725471547083749240728742706174518041712092547254715470834072874274518041712070837492407287427061804172547154708374924072605287425061804182a981a942a6a96498647654725470837492a4526052874240518041502192547254215474924051502182a981a942a686a4a96498649254725421547492a45242a686a4925472547492a45282a642a692547254a45242a69154a452))).map Grid.toRows)
private def box36647_15_gram291_run8 : Option (Grid 11) := box36647_15_gram291_run8Rows.map Grid.ofRows
private theorem box36647_15_gram291_run8_eq : (box36647_15_gram291_run0.bind (run row36647Orientation.signs 8 0x1076607571657065769476547083807374926072605287427061765174518041504171207694725471547083749240728742706174518041712092547254715470834072874274518041712070837492407287427061804172547154708374924072605287425061804182a981a942a6a96498647654725470837492a4526052874240518041502192547254215474924051502182a981a942a686a4a96498649254725421547492a45242a686a4925472547492a45282a642a692547254a45242a69154a452)) = box36647_15_gram291_run8 := by decide +kernel

private def box36647_15_gram291_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram291_run8.bind (run row36647Orientation.signs 8 0x1076607571657065769476547083807374926072605287427061765174518041504171207694725471547083749240728742706174518041712092547254715470834072874274518041712070837492407287427061804172547154708374924072605287425061804182a981a942a6a96498647654725470837492a4526052874240518041502192547254215474924051502182a981a942a686a4a96498649254725421547492a45242a686a4925472547492a452))).map Grid.toRows)
private def box36647_15_gram291_run16 : Option (Grid 11) := box36647_15_gram291_run16Rows.map Grid.ofRows
private theorem box36647_15_gram291_run16_eq : (box36647_15_gram291_run8.bind (run row36647Orientation.signs 8 0x1076607571657065769476547083807374926072605287427061765174518041504171207694725471547083749240728742706174518041712092547254715470834072874274518041712070837492407287427061804172547154708374924072605287425061804182a981a942a6a96498647654725470837492a4526052874240518041502192547254215474924051502182a981a942a686a4a96498649254725421547492a45242a686a4925472547492a452)) = box36647_15_gram291_run16 := by decide +kernel

private def box36647_15_gram291_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram291_run16.bind (run row36647Orientation.signs 8 0x1076607571657065769476547083807374926072605287427061765174518041504171207694725471547083749240728742706174518041712092547254715470834072874274518041712070837492407287427061804172547154708374924072605287425061804182a981a942a6a96498647654725470837492a4526052874240518041502192547254215474924051502182a981a942a686a4a9649864925472542154))).map Grid.toRows)
private def box36647_15_gram291_run24 : Option (Grid 11) := box36647_15_gram291_run24Rows.map Grid.ofRows
private theorem box36647_15_gram291_run24_eq : (box36647_15_gram291_run16.bind (run row36647Orientation.signs 8 0x1076607571657065769476547083807374926072605287427061765174518041504171207694725471547083749240728742706174518041712092547254715470834072874274518041712070837492407287427061804172547154708374924072605287425061804182a981a942a6a96498647654725470837492a4526052874240518041502192547254215474924051502182a981a942a686a4a9649864925472542154)) = box36647_15_gram291_run24 := by decide +kernel

private def box36647_15_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram291_run24.bind (run row36647Orientation.signs 8 0x1076607571657065769476547083807374926072605287427061765174518041504171207694725471547083749240728742706174518041712092547254715470834072874274518041712070837492407287427061804172547154708374924072605287425061804182a981a942a6a96498647654725470837492a4526052874240518041502192547254215474924051502182a9))).map Grid.toRows)
private def box36647_15_gram291_run32 : Option (Grid 11) := box36647_15_gram291_run32Rows.map Grid.ofRows
private theorem box36647_15_gram291_run32_eq : (box36647_15_gram291_run24.bind (run row36647Orientation.signs 8 0x1076607571657065769476547083807374926072605287427061765174518041504171207694725471547083749240728742706174518041712092547254715470834072874274518041712070837492407287427061804172547154708374924072605287425061804182a981a942a6a96498647654725470837492a4526052874240518041502192547254215474924051502182a9)) = box36647_15_gram291_run32 := by decide +kernel

private def box36647_15_gram291_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram291_run32.bind (run row36647Orientation.signs 8 0x1076607571657065769476547083807374926072605287427061765174518041504171207694725471547083749240728742706174518041712092547254715470834072874274518041712070837492407287427061804172547154708374924072605287425061804182a981a942a6a96498647654725470837492a4526052874240518041))).map Grid.toRows)
private def box36647_15_gram291_run40 : Option (Grid 11) := box36647_15_gram291_run40Rows.map Grid.ofRows
private theorem box36647_15_gram291_run40_eq : (box36647_15_gram291_run32.bind (run row36647Orientation.signs 8 0x1076607571657065769476547083807374926072605287427061765174518041504171207694725471547083749240728742706174518041712092547254715470834072874274518041712070837492407287427061804172547154708374924072605287425061804182a981a942a6a96498647654725470837492a4526052874240518041)) = box36647_15_gram291_run40 := by decide +kernel

private def box36647_15_gram291_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram291_run40.bind (run row36647Orientation.signs 8 0x1076607571657065769476547083807374926072605287427061765174518041504171207694725471547083749240728742706174518041712092547254715470834072874274518041712070837492407287427061804172547154708374924072605287425061804182a981a942a6a96498647654))).map Grid.toRows)
private def box36647_15_gram291_run48 : Option (Grid 11) := box36647_15_gram291_run48Rows.map Grid.ofRows
private theorem box36647_15_gram291_run48_eq : (box36647_15_gram291_run40.bind (run row36647Orientation.signs 8 0x1076607571657065769476547083807374926072605287427061765174518041504171207694725471547083749240728742706174518041712092547254715470834072874274518041712070837492407287427061804172547154708374924072605287425061804182a981a942a6a96498647654)) = box36647_15_gram291_run48 := by decide +kernel

private def box36647_15_gram291_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram291_run48.bind (run row36647Orientation.signs 8 0x107660757165706576947654708380737492607260528742706176517451804150417120769472547154708374924072874270617451804171209254725471547083407287427451804171207083749240728742706180417254715470837492407260528742))).map Grid.toRows)
private def box36647_15_gram291_run56 : Option (Grid 11) := box36647_15_gram291_run56Rows.map Grid.ofRows
private theorem box36647_15_gram291_run56_eq : (box36647_15_gram291_run48.bind (run row36647Orientation.signs 8 0x107660757165706576947654708380737492607260528742706176517451804150417120769472547154708374924072874270617451804171209254725471547083407287427451804171207083749240728742706180417254715470837492407260528742)) = box36647_15_gram291_run56 := by decide +kernel

private def box36647_15_gram291_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram291_run56.bind (run row36647Orientation.signs 8 0x1076607571657065769476547083807374926072605287427061765174518041504171207694725471547083749240728742706174518041712092547254715470834072874274518041712070837492407287427061))).map Grid.toRows)
private def box36647_15_gram291_run64 : Option (Grid 11) := box36647_15_gram291_run64Rows.map Grid.ofRows
private theorem box36647_15_gram291_run64_eq : (box36647_15_gram291_run56.bind (run row36647Orientation.signs 8 0x1076607571657065769476547083807374926072605287427061765174518041504171207694725471547083749240728742706174518041712092547254715470834072874274518041712070837492407287427061)) = box36647_15_gram291_run64 := by decide +kernel

private def box36647_15_gram291_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram291_run64.bind (run row36647Orientation.signs 8 0x10766075716570657694765470838073749260726052874270617651745180415041712076947254715470837492407287427061745180417120925472547154708340728742))).map Grid.toRows)
private def box36647_15_gram291_run72 : Option (Grid 11) := box36647_15_gram291_run72Rows.map Grid.ofRows
private theorem box36647_15_gram291_run72_eq : (box36647_15_gram291_run64.bind (run row36647Orientation.signs 8 0x10766075716570657694765470838073749260726052874270617651745180415041712076947254715470837492407287427061745180417120925472547154708340728742)) = box36647_15_gram291_run72 := by decide +kernel

private def box36647_15_gram291_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram291_run72.bind (run row36647Orientation.signs 8 0x107660757165706576947654708380737492607260528742706176517451804150417120769472547154708374924072874270617451))).map Grid.toRows)
private def box36647_15_gram291_run80 : Option (Grid 11) := box36647_15_gram291_run80Rows.map Grid.ofRows
private theorem box36647_15_gram291_run80_eq : (box36647_15_gram291_run72.bind (run row36647Orientation.signs 8 0x107660757165706576947654708380737492607260528742706176517451804150417120769472547154708374924072874270617451)) = box36647_15_gram291_run80 := by decide +kernel

private def box36647_15_gram291_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram291_run80.bind (run row36647Orientation.signs 8 0x1076607571657065769476547083807374926072605287427061765174518041504171207694))).map Grid.toRows)
private def box36647_15_gram291_run88 : Option (Grid 11) := box36647_15_gram291_run88Rows.map Grid.ofRows
private theorem box36647_15_gram291_run88_eq : (box36647_15_gram291_run80.bind (run row36647Orientation.signs 8 0x1076607571657065769476547083807374926072605287427061765174518041504171207694)) = box36647_15_gram291_run88 := by decide +kernel

private def box36647_15_gram291_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram291_run88.bind (run row36647Orientation.signs 8 0x10766075716570657694765470838073749260726052))).map Grid.toRows)
private def box36647_15_gram291_run96 : Option (Grid 11) := box36647_15_gram291_run96Rows.map Grid.ofRows
private theorem box36647_15_gram291_run96_eq : (box36647_15_gram291_run88.bind (run row36647Orientation.signs 8 0x10766075716570657694765470838073749260726052)) = box36647_15_gram291_run96 := by decide +kernel

private def box36647_15_gram291_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram291_run96.bind (run row36647Orientation.signs 3 0x107660757165))).map Grid.toRows)
private def box36647_15_gram291_run104 : Option (Grid 11) := box36647_15_gram291_run104Rows.map Grid.ofRows
private theorem box36647_15_gram291_run104_eq : (box36647_15_gram291_run96.bind (run row36647Orientation.signs 3 0x107660757165)) = box36647_15_gram291_run104 := by decide +kernel

private theorem box36647_15_gram291_run : box36647_15_gram287_right.bind (run row36647Orientation.signs 107 0x1076607571657065769476547083807374926072605287427061765174518041504171207694725471547083749240728742706174518041712092547254715470834072874274518041712070837492407287427061804172547154708374924072605287425061804182a981a942a6a96498647654725470837492a4526052874240518041502192547254215474924051502182a981a942a686a4a96498649254725421547492a45242a686a4925472547492a45282a642a692547254a45242a69154a45242a67495a465a265a165956461546152) = box36647_15_gram291_run104 :=
  run_from_eq row36647Orientation.signs 8 99 0x1076607571657065769476547083807374926072605287427061765174518041504171207694725471547083749240728742706174518041712092547254715470834072874274518041712070837492407287427061804172547154708374924072605287425061804182a981a942a6a96498647654725470837492a4526052874240518041502192547254215474924051502182a981a942a686a4a96498649254725421547492a45242a686a4925472547492a45282a642a692547254a45242a69154a45242a67495a465a265a165956461546152 box36647_15_gram291_run0_eq (run_from_eq row36647Orientation.signs 8 91 0x1076607571657065769476547083807374926072605287427061765174518041504171207694725471547083749240728742706174518041712092547254715470834072874274518041712070837492407287427061804172547154708374924072605287425061804182a981a942a6a96498647654725470837492a4526052874240518041502192547254215474924051502182a981a942a686a4a96498649254725421547492a45242a686a4925472547492a45282a642a692547254a45242a69154a452 box36647_15_gram291_run8_eq (run_from_eq row36647Orientation.signs 8 83 0x1076607571657065769476547083807374926072605287427061765174518041504171207694725471547083749240728742706174518041712092547254715470834072874274518041712070837492407287427061804172547154708374924072605287425061804182a981a942a6a96498647654725470837492a4526052874240518041502192547254215474924051502182a981a942a686a4a96498649254725421547492a45242a686a4925472547492a452 box36647_15_gram291_run16_eq (run_from_eq row36647Orientation.signs 8 75 0x1076607571657065769476547083807374926072605287427061765174518041504171207694725471547083749240728742706174518041712092547254715470834072874274518041712070837492407287427061804172547154708374924072605287425061804182a981a942a6a96498647654725470837492a4526052874240518041502192547254215474924051502182a981a942a686a4a9649864925472542154 box36647_15_gram291_run24_eq (run_from_eq row36647Orientation.signs 8 67 0x1076607571657065769476547083807374926072605287427061765174518041504171207694725471547083749240728742706174518041712092547254715470834072874274518041712070837492407287427061804172547154708374924072605287425061804182a981a942a6a96498647654725470837492a4526052874240518041502192547254215474924051502182a9 box36647_15_gram291_run32_eq (run_from_eq row36647Orientation.signs 8 59 0x1076607571657065769476547083807374926072605287427061765174518041504171207694725471547083749240728742706174518041712092547254715470834072874274518041712070837492407287427061804172547154708374924072605287425061804182a981a942a6a96498647654725470837492a4526052874240518041 box36647_15_gram291_run40_eq (run_from_eq row36647Orientation.signs 8 51 0x1076607571657065769476547083807374926072605287427061765174518041504171207694725471547083749240728742706174518041712092547254715470834072874274518041712070837492407287427061804172547154708374924072605287425061804182a981a942a6a96498647654 box36647_15_gram291_run48_eq (run_from_eq row36647Orientation.signs 8 43 0x107660757165706576947654708380737492607260528742706176517451804150417120769472547154708374924072874270617451804171209254725471547083407287427451804171207083749240728742706180417254715470837492407260528742 box36647_15_gram291_run56_eq (run_from_eq row36647Orientation.signs 8 35 0x1076607571657065769476547083807374926072605287427061765174518041504171207694725471547083749240728742706174518041712092547254715470834072874274518041712070837492407287427061 box36647_15_gram291_run64_eq (run_from_eq row36647Orientation.signs 8 27 0x10766075716570657694765470838073749260726052874270617651745180415041712076947254715470837492407287427061745180417120925472547154708340728742 box36647_15_gram291_run72_eq (run_from_eq row36647Orientation.signs 8 19 0x107660757165706576947654708380737492607260528742706176517451804150417120769472547154708374924072874270617451 box36647_15_gram291_run80_eq (run_from_eq row36647Orientation.signs 8 11 0x1076607571657065769476547083807374926072605287427061765174518041504171207694 box36647_15_gram291_run88_eq (run_from_eq row36647Orientation.signs 8 3 0x10766075716570657694765470838073749260726052 box36647_15_gram291_run96_eq (box36647_15_gram291_run104_eq)))))))))))))

def box36647_15_gram291 : Tree 11 := .close 107 0x1076607571657065769476547083807374926072605287427061765174518041504171207694725471547083749240728742706174518041712092547254715470834072874274518041712070837492407287427061804172547154708374924072605287425061804182a981a942a6a96498647654725470837492a4526052874240518041502192547254215474924051502182a981a942a686a4a96498649254725421547492a45242a686a4925472547492a45282a642a692547254a45242a69154a45242a67495a465a265a165956461546152
private theorem box36647_15_gram291_checked : box36647_15_gram291.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram287_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram291_run (by decide +kernel)

def box36647_15_gram287 : Tree 11 := .split 1 0x42a6 5 6 (90587810997658) box36647_15_gram288 box36647_15_gram291
private theorem box36647_15_gram287_checked : box36647_15_gram287.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram273_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram287_run box36647_15_gram287_left_eq box36647_15_gram287_right_eq box36647_15_gram288_checked box36647_15_gram291_checked

def box36647_15_gram273 : Tree 11 := .split 6 0x6152425121a6619491549564 4 6 (-188816934543098) box36647_15_gram274 box36647_15_gram287
theorem box36647_15_gram273_checked : box36647_15_gram273.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram272_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram273_run box36647_15_gram273_left_eq box36647_15_gram273_right_eq box36647_15_gram274_checked box36647_15_gram287_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
