module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram5_left.bind (run row36647Orientation.signs 8 0xa26565a2a2654265216565a221a6a2656194915465a261a5a2659564))).map Grid.toRows)
private def box36647_12_gram6_run0 : Option (Grid 11) := box36647_12_gram6_run0Rows.map Grid.ofRows
private theorem box36647_12_gram6_run0_eq : (box36647_12_gram5_left.bind (run row36647Orientation.signs 8 0xa26565a2a2654265216565a221a6a2656194915465a261a5a2659564)) = box36647_12_gram6_run0 := by decide +kernel

private def box36647_12_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram6_run0.bind (run row36647Orientation.signs 6 0xa26565a2a2654265216565a2))).map Grid.toRows)
private def box36647_12_gram6_run8 : Option (Grid 11) := box36647_12_gram6_run8Rows.map Grid.ofRows
private theorem box36647_12_gram6_run8_eq : (box36647_12_gram6_run0.bind (run row36647Orientation.signs 6 0xa26565a2a2654265216565a2)) = box36647_12_gram6_run8 := by decide +kernel

private theorem box36647_12_gram6_run : box36647_12_gram5_left.bind (run row36647Orientation.signs 14 0xa26565a2a2654265216565a221a6a2656194915465a261a5a2659564) = box36647_12_gram6_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0xa26565a2a2654265216565a221a6a2656194915465a261a5a2659564 box36647_12_gram6_run0_eq (box36647_12_gram6_run8_eq)

private def box36647_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram6_run8 0 0 4 5 (25825980293135) false).map Grid.toRows)
private def box36647_12_gram6_left : Option (Grid 11) := box36647_12_gram6_leftRows.map Grid.ofRows
private theorem box36647_12_gram6_left_eq : splitChild? row36647Orientation.signs box36647_12_gram6_run8 0 0 4 5 (25825980293135) false = box36647_12_gram6_left := by decide +kernel

private def box36647_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram6_run8 0 0 4 5 (25825980293135) true).map Grid.toRows)
private def box36647_12_gram6_right : Option (Grid 11) := box36647_12_gram6_rightRows.map Grid.ofRows
private theorem box36647_12_gram6_right_eq : splitChild? row36647Orientation.signs box36647_12_gram6_run8 0 0 4 5 (25825980293135) true = box36647_12_gram6_right := by decide +kernel

private def box36647_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram6_left.bind (run row36647Orientation.signs 7 0x915465a2a465a26565a2a4524251))).map Grid.toRows)
private def box36647_12_gram7_run0 : Option (Grid 11) := box36647_12_gram7_run0Rows.map Grid.ofRows
private theorem box36647_12_gram7_run0_eq : (box36647_12_gram6_left.bind (run row36647Orientation.signs 7 0x915465a2a465a26565a2a4524251)) = box36647_12_gram7_run0 := by decide +kernel

private theorem box36647_12_gram7_run : box36647_12_gram6_left.bind (run row36647Orientation.signs 7 0x915465a2a465a26565a2a4524251) = box36647_12_gram7_run0 :=
  box36647_12_gram7_run0_eq

private def box36647_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram7_run0 0 0 4 6 (-174951694146126) false).map Grid.toRows)
private def box36647_12_gram7_left : Option (Grid 11) := box36647_12_gram7_leftRows.map Grid.ofRows
private theorem box36647_12_gram7_left_eq : splitChild? row36647Orientation.signs box36647_12_gram7_run0 0 0 4 6 (-174951694146126) false = box36647_12_gram7_left := by decide +kernel

private def box36647_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram7_run0 0 0 4 6 (-174951694146126) true).map Grid.toRows)
private def box36647_12_gram7_right : Option (Grid 11) := box36647_12_gram7_rightRows.map Grid.ofRows
private theorem box36647_12_gram7_right_eq : splitChild? row36647Orientation.signs box36647_12_gram7_run0 0 0 4 6 (-174951694146126) true = box36647_12_gram7_right := by decide +kernel

private def box36647_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram7_left.bind (run row36647Orientation.signs 8 0x721071657694708380737492809290729842874282a6927676948654765472547083827374928092874282a9725474929842904192a682a5a984a9649864856491544051502185a6a4654265216586a48694619495646154))).map Grid.toRows)
private def box36647_12_gram8_run0 : Option (Grid 11) := box36647_12_gram8_run0Rows.map Grid.ofRows
private theorem box36647_12_gram8_run0_eq : (box36647_12_gram7_left.bind (run row36647Orientation.signs 8 0x721071657694708380737492809290729842874282a6927676948654765472547083827374928092874282a9725474929842904192a682a5a984a9649864856491544051502185a6a4654265216586a48694619495646154)) = box36647_12_gram8_run0 := by decide +kernel

private def box36647_12_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram8_run0.bind (run row36647Orientation.signs 8 0x721071657694708380737492809290729842874282a6927676948654765472547083827374928092874282a9725474929842904192a682a5a984a9649864856491544051502185a6))).map Grid.toRows)
private def box36647_12_gram8_run8 : Option (Grid 11) := box36647_12_gram8_run8Rows.map Grid.ofRows
private theorem box36647_12_gram8_run8_eq : (box36647_12_gram8_run0.bind (run row36647Orientation.signs 8 0x721071657694708380737492809290729842874282a6927676948654765472547083827374928092874282a9725474929842904192a682a5a984a9649864856491544051502185a6)) = box36647_12_gram8_run8 := by decide +kernel

private def box36647_12_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram8_run8.bind (run row36647Orientation.signs 8 0x721071657694708380737492809290729842874282a6927676948654765472547083827374928092874282a9725474929842904192a682a5))).map Grid.toRows)
private def box36647_12_gram8_run16 : Option (Grid 11) := box36647_12_gram8_run16Rows.map Grid.ofRows
private theorem box36647_12_gram8_run16_eq : (box36647_12_gram8_run8.bind (run row36647Orientation.signs 8 0x721071657694708380737492809290729842874282a6927676948654765472547083827374928092874282a9725474929842904192a682a5)) = box36647_12_gram8_run16 := by decide +kernel

private def box36647_12_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram8_run16.bind (run row36647Orientation.signs 8 0x721071657694708380737492809290729842874282a6927676948654765472547083827374928092))).map Grid.toRows)
private def box36647_12_gram8_run24 : Option (Grid 11) := box36647_12_gram8_run24Rows.map Grid.ofRows
private theorem box36647_12_gram8_run24_eq : (box36647_12_gram8_run16.bind (run row36647Orientation.signs 8 0x721071657694708380737492809290729842874282a6927676948654765472547083827374928092)) = box36647_12_gram8_run24 := by decide +kernel

private def box36647_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram8_run24.bind (run row36647Orientation.signs 8 0x721071657694708380737492809290729842874282a69276))).map Grid.toRows)
private def box36647_12_gram8_run32 : Option (Grid 11) := box36647_12_gram8_run32Rows.map Grid.ofRows
private theorem box36647_12_gram8_run32_eq : (box36647_12_gram8_run24.bind (run row36647Orientation.signs 8 0x721071657694708380737492809290729842874282a69276)) = box36647_12_gram8_run32 := by decide +kernel

private def box36647_12_gram8_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram8_run32.bind (run row36647Orientation.signs 4 0x7210716576947083))).map Grid.toRows)
private def box36647_12_gram8_run40 : Option (Grid 11) := box36647_12_gram8_run40Rows.map Grid.ofRows
private theorem box36647_12_gram8_run40_eq : (box36647_12_gram8_run32.bind (run row36647Orientation.signs 4 0x7210716576947083)) = box36647_12_gram8_run40 := by decide +kernel

private theorem box36647_12_gram8_run : box36647_12_gram7_left.bind (run row36647Orientation.signs 44 0x721071657694708380737492809290729842874282a6927676948654765472547083827374928092874282a9725474929842904192a682a5a984a9649864856491544051502185a6a4654265216586a48694619495646154) = box36647_12_gram8_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x721071657694708380737492809290729842874282a6927676948654765472547083827374928092874282a9725474929842904192a682a5a984a9649864856491544051502185a6a4654265216586a48694619495646154 box36647_12_gram8_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x721071657694708380737492809290729842874282a6927676948654765472547083827374928092874282a9725474929842904192a682a5a984a9649864856491544051502185a6 box36647_12_gram8_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x721071657694708380737492809290729842874282a6927676948654765472547083827374928092874282a9725474929842904192a682a5 box36647_12_gram8_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x721071657694708380737492809290729842874282a6927676948654765472547083827374928092 box36647_12_gram8_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x721071657694708380737492809290729842874282a69276 box36647_12_gram8_run32_eq (box36647_12_gram8_run40_eq)))))

def box36647_12_gram8 : Tree 11 := .close 44 0x721071657694708380737492809290729842874282a6927676948654765472547083827374928092874282a9725474929842904192a682a5a984a9649864856491544051502185a6a4654265216586a48694619495646154
private theorem box36647_12_gram8_checked : box36647_12_gram8.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram8_run (by decide +kernel)

private def box36647_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram7_right.bind (run row36647Orientation.signs 8 0x7496765472547083827376928742327074967654725482737692874274967654725470838273769274967654725476928742749676547254749676927654725482a980a974969864765476927492904186a4a984a96492549154a062605260514051502182a5a465426521656194956485646154))).map Grid.toRows)
private def box36647_12_gram9_run0 : Option (Grid 11) := box36647_12_gram9_run0Rows.map Grid.ofRows
private theorem box36647_12_gram9_run0_eq : (box36647_12_gram7_right.bind (run row36647Orientation.signs 8 0x7496765472547083827376928742327074967654725482737692874274967654725470838273769274967654725476928742749676547254749676927654725482a980a974969864765476927492904186a4a984a96492549154a062605260514051502182a5a465426521656194956485646154)) = box36647_12_gram9_run0 := by decide +kernel

private def box36647_12_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram9_run0.bind (run row36647Orientation.signs 8 0x7496765472547083827376928742327074967654725482737692874274967654725470838273769274967654725476928742749676547254749676927654725482a980a974969864765476927492904186a4a984a96492549154a0626052605140515021))).map Grid.toRows)
private def box36647_12_gram9_run8 : Option (Grid 11) := box36647_12_gram9_run8Rows.map Grid.ofRows
private theorem box36647_12_gram9_run8_eq : (box36647_12_gram9_run0.bind (run row36647Orientation.signs 8 0x7496765472547083827376928742327074967654725482737692874274967654725470838273769274967654725476928742749676547254749676927654725482a980a974969864765476927492904186a4a984a96492549154a0626052605140515021)) = box36647_12_gram9_run8 := by decide +kernel

private def box36647_12_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram9_run8.bind (run row36647Orientation.signs 8 0x7496765472547083827376928742327074967654725482737692874274967654725470838273769274967654725476928742749676547254749676927654725482a980a974969864765476927492904186a4a984))).map Grid.toRows)
private def box36647_12_gram9_run16 : Option (Grid 11) := box36647_12_gram9_run16Rows.map Grid.ofRows
private theorem box36647_12_gram9_run16_eq : (box36647_12_gram9_run8.bind (run row36647Orientation.signs 8 0x7496765472547083827376928742327074967654725482737692874274967654725470838273769274967654725476928742749676547254749676927654725482a980a974969864765476927492904186a4a984)) = box36647_12_gram9_run16 := by decide +kernel

private def box36647_12_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram9_run16.bind (run row36647Orientation.signs 8 0x7496765472547083827376928742327074967654725482737692874274967654725470838273769274967654725476928742749676547254749676927654725482a980a9))).map Grid.toRows)
private def box36647_12_gram9_run24 : Option (Grid 11) := box36647_12_gram9_run24Rows.map Grid.ofRows
private theorem box36647_12_gram9_run24_eq : (box36647_12_gram9_run16.bind (run row36647Orientation.signs 8 0x7496765472547083827376928742327074967654725482737692874274967654725470838273769274967654725476928742749676547254749676927654725482a980a9)) = box36647_12_gram9_run24 := by decide +kernel

private def box36647_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram9_run24.bind (run row36647Orientation.signs 8 0x74967654725470838273769287423270749676547254827376928742749676547254708382737692749676547254769287427496))).map Grid.toRows)
private def box36647_12_gram9_run32 : Option (Grid 11) := box36647_12_gram9_run32Rows.map Grid.ofRows
private theorem box36647_12_gram9_run32_eq : (box36647_12_gram9_run24.bind (run row36647Orientation.signs 8 0x74967654725470838273769287423270749676547254827376928742749676547254708382737692749676547254769287427496)) = box36647_12_gram9_run32 := by decide +kernel

private def box36647_12_gram9_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram9_run32.bind (run row36647Orientation.signs 8 0x749676547254708382737692874232707496765472548273769287427496765472547083))).map Grid.toRows)
private def box36647_12_gram9_run40 : Option (Grid 11) := box36647_12_gram9_run40Rows.map Grid.ofRows
private theorem box36647_12_gram9_run40_eq : (box36647_12_gram9_run32.bind (run row36647Orientation.signs 8 0x749676547254708382737692874232707496765472548273769287427496765472547083)) = box36647_12_gram9_run40 := by decide +kernel

private def box36647_12_gram9_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram9_run40.bind (run row36647Orientation.signs 8 0x7496765472547083827376928742327074967654))).map Grid.toRows)
private def box36647_12_gram9_run48 : Option (Grid 11) := box36647_12_gram9_run48Rows.map Grid.ofRows
private theorem box36647_12_gram9_run48_eq : (box36647_12_gram9_run40.bind (run row36647Orientation.signs 8 0x7496765472547083827376928742327074967654)) = box36647_12_gram9_run48 := by decide +kernel

private def box36647_12_gram9_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram9_run48.bind (run row36647Orientation.signs 2 0x74967654))).map Grid.toRows)
private def box36647_12_gram9_run56 : Option (Grid 11) := box36647_12_gram9_run56Rows.map Grid.ofRows
private theorem box36647_12_gram9_run56_eq : (box36647_12_gram9_run48.bind (run row36647Orientation.signs 2 0x74967654)) = box36647_12_gram9_run56 := by decide +kernel

private theorem box36647_12_gram9_run : box36647_12_gram7_right.bind (run row36647Orientation.signs 58 0x7496765472547083827376928742327074967654725482737692874274967654725470838273769274967654725476928742749676547254749676927654725482a980a974969864765476927492904186a4a984a96492549154a062605260514051502182a5a465426521656194956485646154) = box36647_12_gram9_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0x7496765472547083827376928742327074967654725482737692874274967654725470838273769274967654725476928742749676547254749676927654725482a980a974969864765476927492904186a4a984a96492549154a062605260514051502182a5a465426521656194956485646154 box36647_12_gram9_run0_eq (run_from_eq row36647Orientation.signs 8 42 0x7496765472547083827376928742327074967654725482737692874274967654725470838273769274967654725476928742749676547254749676927654725482a980a974969864765476927492904186a4a984a96492549154a0626052605140515021 box36647_12_gram9_run8_eq (run_from_eq row36647Orientation.signs 8 34 0x7496765472547083827376928742327074967654725482737692874274967654725470838273769274967654725476928742749676547254749676927654725482a980a974969864765476927492904186a4a984 box36647_12_gram9_run16_eq (run_from_eq row36647Orientation.signs 8 26 0x7496765472547083827376928742327074967654725482737692874274967654725470838273769274967654725476928742749676547254749676927654725482a980a9 box36647_12_gram9_run24_eq (run_from_eq row36647Orientation.signs 8 18 0x74967654725470838273769287423270749676547254827376928742749676547254708382737692749676547254769287427496 box36647_12_gram9_run32_eq (run_from_eq row36647Orientation.signs 8 10 0x749676547254708382737692874232707496765472548273769287427496765472547083 box36647_12_gram9_run40_eq (run_from_eq row36647Orientation.signs 8 2 0x7496765472547083827376928742327074967654 box36647_12_gram9_run48_eq (box36647_12_gram9_run56_eq)))))))

private def box36647_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram9_run56 0 0 4 5 (13398837472052) false).map Grid.toRows)
private def box36647_12_gram9_left : Option (Grid 11) := box36647_12_gram9_leftRows.map Grid.ofRows
private theorem box36647_12_gram9_left_eq : splitChild? row36647Orientation.signs box36647_12_gram9_run56 0 0 4 5 (13398837472052) false = box36647_12_gram9_left := by decide +kernel

private def box36647_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram9_run56 0 0 4 5 (13398837472052) true).map Grid.toRows)
private def box36647_12_gram9_right : Option (Grid 11) := box36647_12_gram9_rightRows.map Grid.ofRows
private theorem box36647_12_gram9_right_eq : splitChild? row36647Orientation.signs box36647_12_gram9_run56 0 0 4 5 (13398837472052) true = box36647_12_gram9_right := by decide +kernel

private def box36647_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram9_left.bind (run row36647Orientation.signs 8 0x5210509721659564615470838073809298428742904182a992766495a96476547254827376927492874240519541a4654265925472549154))).map Grid.toRows)
private def box36647_12_gram10_run0 : Option (Grid 11) := box36647_12_gram10_run0Rows.map Grid.ofRows
private theorem box36647_12_gram10_run0_eq : (box36647_12_gram9_left.bind (run row36647Orientation.signs 8 0x5210509721659564615470838073809298428742904182a992766495a96476547254827376927492874240519541a4654265925472549154)) = box36647_12_gram10_run0 := by decide +kernel

private def box36647_12_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram10_run0.bind (run row36647Orientation.signs 8 0x5210509721659564615470838073809298428742904182a992766495a96476547254827376927492))).map Grid.toRows)
private def box36647_12_gram10_run8 : Option (Grid 11) := box36647_12_gram10_run8Rows.map Grid.ofRows
private theorem box36647_12_gram10_run8_eq : (box36647_12_gram10_run0.bind (run row36647Orientation.signs 8 0x5210509721659564615470838073809298428742904182a992766495a96476547254827376927492)) = box36647_12_gram10_run8 := by decide +kernel

private def box36647_12_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram10_run8.bind (run row36647Orientation.signs 8 0x5210509721659564615470838073809298428742904182a9))).map Grid.toRows)
private def box36647_12_gram10_run16 : Option (Grid 11) := box36647_12_gram10_run16Rows.map Grid.ofRows
private theorem box36647_12_gram10_run16_eq : (box36647_12_gram10_run8.bind (run row36647Orientation.signs 8 0x5210509721659564615470838073809298428742904182a9)) = box36647_12_gram10_run16 := by decide +kernel

private def box36647_12_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram10_run16.bind (run row36647Orientation.signs 4 0x5210509721659564))).map Grid.toRows)
private def box36647_12_gram10_run24 : Option (Grid 11) := box36647_12_gram10_run24Rows.map Grid.ofRows
private theorem box36647_12_gram10_run24_eq : (box36647_12_gram10_run16.bind (run row36647Orientation.signs 4 0x5210509721659564)) = box36647_12_gram10_run24 := by decide +kernel

private theorem box36647_12_gram10_run : box36647_12_gram9_left.bind (run row36647Orientation.signs 28 0x5210509721659564615470838073809298428742904182a992766495a96476547254827376927492874240519541a4654265925472549154) = box36647_12_gram10_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x5210509721659564615470838073809298428742904182a992766495a96476547254827376927492874240519541a4654265925472549154 box36647_12_gram10_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x5210509721659564615470838073809298428742904182a992766495a96476547254827376927492 box36647_12_gram10_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x5210509721659564615470838073809298428742904182a9 box36647_12_gram10_run16_eq (box36647_12_gram10_run24_eq)))

def box36647_12_gram10 : Tree 11 := .close 28 0x5210509721659564615470838073809298428742904182a992766495a96476547254827376927492874240519541a4654265925472549154
private theorem box36647_12_gram10_checked : box36647_12_gram10.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram10_run (by decide +kernel)

private def box36647_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram9_right.bind (run row36647Orientation.signs 8 0x52105097708380738092907298428742904182a992767654725470838273769274928092407298428742327082a97496a9849574a9647654925472549154708382737692874282a974969276a46542659564765472548273769287423270))).map Grid.toRows)
private def box36647_12_gram11_run0 : Option (Grid 11) := box36647_12_gram11_run0Rows.map Grid.ofRows
private theorem box36647_12_gram11_run0_eq : (box36647_12_gram9_right.bind (run row36647Orientation.signs 8 0x52105097708380738092907298428742904182a992767654725470838273769274928092407298428742327082a97496a9849574a9647654925472549154708382737692874282a974969276a46542659564765472548273769287423270)) = box36647_12_gram11_run0 := by decide +kernel

private def box36647_12_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram11_run0.bind (run row36647Orientation.signs 8 0x52105097708380738092907298428742904182a992767654725470838273769274928092407298428742327082a97496a9849574a9647654925472549154708382737692874282a974969276a465))).map Grid.toRows)
private def box36647_12_gram11_run8 : Option (Grid 11) := box36647_12_gram11_run8Rows.map Grid.ofRows
private theorem box36647_12_gram11_run8_eq : (box36647_12_gram11_run0.bind (run row36647Orientation.signs 8 0x52105097708380738092907298428742904182a992767654725470838273769274928092407298428742327082a97496a9849574a9647654925472549154708382737692874282a974969276a465)) = box36647_12_gram11_run8 := by decide +kernel

private def box36647_12_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram11_run8.bind (run row36647Orientation.signs 8 0x52105097708380738092907298428742904182a992767654725470838273769274928092407298428742327082a97496a9849574a9647654925472549154))).map Grid.toRows)
private def box36647_12_gram11_run16 : Option (Grid 11) := box36647_12_gram11_run16Rows.map Grid.ofRows
private theorem box36647_12_gram11_run16_eq : (box36647_12_gram11_run8.bind (run row36647Orientation.signs 8 0x52105097708380738092907298428742904182a992767654725470838273769274928092407298428742327082a97496a9849574a9647654925472549154)) = box36647_12_gram11_run16 := by decide +kernel

private def box36647_12_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram11_run16.bind (run row36647Orientation.signs 8 0x52105097708380738092907298428742904182a992767654725470838273769274928092407298428742327082a9))).map Grid.toRows)
private def box36647_12_gram11_run24 : Option (Grid 11) := box36647_12_gram11_run24Rows.map Grid.ofRows
private theorem box36647_12_gram11_run24_eq : (box36647_12_gram11_run16.bind (run row36647Orientation.signs 8 0x52105097708380738092907298428742904182a992767654725470838273769274928092407298428742327082a9)) = box36647_12_gram11_run24 := by decide +kernel

private def box36647_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram11_run24.bind (run row36647Orientation.signs 8 0x52105097708380738092907298428742904182a992767654725470838273))).map Grid.toRows)
private def box36647_12_gram11_run32 : Option (Grid 11) := box36647_12_gram11_run32Rows.map Grid.ofRows
private theorem box36647_12_gram11_run32_eq : (box36647_12_gram11_run24.bind (run row36647Orientation.signs 8 0x52105097708380738092907298428742904182a992767654725470838273)) = box36647_12_gram11_run32 := by decide +kernel

private def box36647_12_gram11_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram11_run32.bind (run row36647Orientation.signs 7 0x5210509770838073809290729842))).map Grid.toRows)
private def box36647_12_gram11_run40 : Option (Grid 11) := box36647_12_gram11_run40Rows.map Grid.ofRows
private theorem box36647_12_gram11_run40_eq : (box36647_12_gram11_run32.bind (run row36647Orientation.signs 7 0x5210509770838073809290729842)) = box36647_12_gram11_run40 := by decide +kernel

private theorem box36647_12_gram11_run : box36647_12_gram9_right.bind (run row36647Orientation.signs 47 0x52105097708380738092907298428742904182a992767654725470838273769274928092407298428742327082a97496a9849574a9647654925472549154708382737692874282a974969276a46542659564765472548273769287423270) = box36647_12_gram11_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x52105097708380738092907298428742904182a992767654725470838273769274928092407298428742327082a97496a9849574a9647654925472549154708382737692874282a974969276a46542659564765472548273769287423270 box36647_12_gram11_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x52105097708380738092907298428742904182a992767654725470838273769274928092407298428742327082a97496a9849574a9647654925472549154708382737692874282a974969276a465 box36647_12_gram11_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x52105097708380738092907298428742904182a992767654725470838273769274928092407298428742327082a97496a9849574a9647654925472549154 box36647_12_gram11_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x52105097708380738092907298428742904182a992767654725470838273769274928092407298428742327082a9 box36647_12_gram11_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x52105097708380738092907298428742904182a992767654725470838273 box36647_12_gram11_run32_eq (box36647_12_gram11_run40_eq)))))

def box36647_12_gram11 : Tree 11 := .close 47 0x52105097708380738092907298428742904182a992767654725470838273769274928092407298428742327082a97496a9849574a9647654925472549154708382737692874282a974969276a46542659564765472548273769287423270
private theorem box36647_12_gram11_checked : box36647_12_gram11.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram11_run (by decide +kernel)

def box36647_12_gram9 : Tree 11 := .split 58 0x7496765472547083827376928742327074967654725482737692874274967654725470838273769274967654725476928742749676547254749676927654725482a980a974969864765476927492904186a4a984a96492549154a062605260514051502182a5a465426521656194956485646154 4 5 (13398837472052) box36647_12_gram10 box36647_12_gram11
private theorem box36647_12_gram9_checked : box36647_12_gram9.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram9_run box36647_12_gram9_left_eq box36647_12_gram9_right_eq box36647_12_gram10_checked box36647_12_gram11_checked

def box36647_12_gram7 : Tree 11 := .split 7 0x915465a2a465a26565a2a4524251 4 6 (-174951694146126) box36647_12_gram8 box36647_12_gram9
private theorem box36647_12_gram7_checked : box36647_12_gram7.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram7_run box36647_12_gram7_left_eq box36647_12_gram7_right_eq box36647_12_gram8_checked box36647_12_gram9_checked

private def box36647_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram6_right.bind (run row36647Orientation.signs 8 0x915465a2a452a2654265956465a24251))).map Grid.toRows)
private def box36647_12_gram12_run0 : Option (Grid 11) := box36647_12_gram12_run0Rows.map Grid.ofRows
private theorem box36647_12_gram12_run0_eq : (box36647_12_gram6_right.bind (run row36647Orientation.signs 8 0x915465a2a452a2654265956465a24251)) = box36647_12_gram12_run0 := by decide +kernel

private theorem box36647_12_gram12_run : box36647_12_gram6_right.bind (run row36647Orientation.signs 8 0x915465a2a452a2654265956465a24251) = box36647_12_gram12_run0 :=
  box36647_12_gram12_run0_eq

private def box36647_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram12_run0 0 0 4 6 (-174951694146126) false).map Grid.toRows)
private def box36647_12_gram12_left : Option (Grid 11) := box36647_12_gram12_leftRows.map Grid.ofRows
private theorem box36647_12_gram12_left_eq : splitChild? row36647Orientation.signs box36647_12_gram12_run0 0 0 4 6 (-174951694146126) false = box36647_12_gram12_left := by decide +kernel

private def box36647_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram12_run0 0 0 4 6 (-174951694146126) true).map Grid.toRows)
private def box36647_12_gram12_right : Option (Grid 11) := box36647_12_gram12_rightRows.map Grid.ofRows
private theorem box36647_12_gram12_right_eq : splitChild? row36647Orientation.signs box36647_12_gram12_run0 0 0 4 6 (-174951694146126) true = box36647_12_gram12_right := by decide +kernel

private def box36647_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram12_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
private def box36647_12_gram13_run0 : Option (Grid 11) := box36647_12_gram13_run0Rows.map Grid.ofRows
private theorem box36647_12_gram13_run0_eq : (box36647_12_gram12_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_12_gram13_run0 := by decide +kernel

private theorem box36647_12_gram13_run : box36647_12_gram12_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_12_gram13_run0 :=
  box36647_12_gram13_run0_eq

private def box36647_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram13_run0 0 0 4 5 (38253123114217) false).map Grid.toRows)
private def box36647_12_gram13_left : Option (Grid 11) := box36647_12_gram13_leftRows.map Grid.ofRows
private theorem box36647_12_gram13_left_eq : splitChild? row36647Orientation.signs box36647_12_gram13_run0 0 0 4 5 (38253123114217) false = box36647_12_gram13_left := by decide +kernel

private def box36647_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram13_run0 0 0 4 5 (38253123114217) true).map Grid.toRows)
private def box36647_12_gram13_right : Option (Grid 11) := box36647_12_gram13_rightRows.map Grid.ofRows
private theorem box36647_12_gram13_right_eq : splitChild? row36647Orientation.signs box36647_12_gram13_run0 0 0 4 5 (38253123114217) true = box36647_12_gram13_right := by decide +kernel

private def box36647_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram13_left.bind (run row36647Orientation.signs 8 0x43a8a384725482737492437287427254749243a87254749272547492904185a682a686a492549154a0626052405150217495a4654265216595646154))).map Grid.toRows)
private def box36647_12_gram14_run0 : Option (Grid 11) := box36647_12_gram14_run0Rows.map Grid.ofRows
private theorem box36647_12_gram14_run0_eq : (box36647_12_gram13_left.bind (run row36647Orientation.signs 8 0x43a8a384725482737492437287427254749243a87254749272547492904185a682a686a492549154a0626052405150217495a4654265216595646154)) = box36647_12_gram14_run0 := by decide +kernel

private def box36647_12_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram14_run0.bind (run row36647Orientation.signs 8 0x43a8a384725482737492437287427254749243a87254749272547492904185a682a686a492549154a0626052))).map Grid.toRows)
private def box36647_12_gram14_run8 : Option (Grid 11) := box36647_12_gram14_run8Rows.map Grid.ofRows
private theorem box36647_12_gram14_run8_eq : (box36647_12_gram14_run0.bind (run row36647Orientation.signs 8 0x43a8a384725482737492437287427254749243a87254749272547492904185a682a686a492549154a0626052)) = box36647_12_gram14_run8 := by decide +kernel

private def box36647_12_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram14_run8.bind (run row36647Orientation.signs 8 0x43a8a384725482737492437287427254749243a87254749272547492))).map Grid.toRows)
private def box36647_12_gram14_run16 : Option (Grid 11) := box36647_12_gram14_run16Rows.map Grid.ofRows
private theorem box36647_12_gram14_run16_eq : (box36647_12_gram14_run8.bind (run row36647Orientation.signs 8 0x43a8a384725482737492437287427254749243a87254749272547492)) = box36647_12_gram14_run16 := by decide +kernel

private def box36647_12_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram14_run16.bind (run row36647Orientation.signs 6 0x43a8a3847254827374924372))).map Grid.toRows)
private def box36647_12_gram14_run24 : Option (Grid 11) := box36647_12_gram14_run24Rows.map Grid.ofRows
private theorem box36647_12_gram14_run24_eq : (box36647_12_gram14_run16.bind (run row36647Orientation.signs 6 0x43a8a3847254827374924372)) = box36647_12_gram14_run24 := by decide +kernel

private theorem box36647_12_gram14_run : box36647_12_gram13_left.bind (run row36647Orientation.signs 30 0x43a8a384725482737492437287427254749243a87254749272547492904185a682a686a492549154a0626052405150217495a4654265216595646154) = box36647_12_gram14_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x43a8a384725482737492437287427254749243a87254749272547492904185a682a686a492549154a0626052405150217495a4654265216595646154 box36647_12_gram14_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x43a8a384725482737492437287427254749243a87254749272547492904185a682a686a492549154a0626052 box36647_12_gram14_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x43a8a384725482737492437287427254749243a87254749272547492 box36647_12_gram14_run16_eq (box36647_12_gram14_run24_eq)))

private def box36647_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram14_run24 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram14_left : Option (Grid 11) := box36647_12_gram14_leftRows.map Grid.ofRows
private theorem box36647_12_gram14_left_eq : splitChild? row36647Orientation.signs box36647_12_gram14_run24 0 0 4 6 (-187378836967209) false = box36647_12_gram14_left := by decide +kernel

private def box36647_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram14_run24 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram14_right : Option (Grid 11) := box36647_12_gram14_rightRows.map Grid.ofRows
private theorem box36647_12_gram14_right_eq : splitChild? row36647Orientation.signs box36647_12_gram14_run24 0 0 4 6 (-187378836967209) true = box36647_12_gram14_right := by decide +kernel

private def box36647_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram14_left.bind (run row36647Orientation.signs 8 0x53715341712031203298538785a682a69276438576945374986485648654765472547154708374928092937243729842874290a143a8538785a682a674969276a4654265a16586a486947694a384a964856476548273807343728742))).map Grid.toRows)
private def box36647_12_gram15_run0 : Option (Grid 11) := box36647_12_gram15_run0Rows.map Grid.ofRows
private theorem box36647_12_gram15_run0_eq : (box36647_12_gram14_left.bind (run row36647Orientation.signs 8 0x53715341712031203298538785a682a69276438576945374986485648654765472547154708374928092937243729842874290a143a8538785a682a674969276a4654265a16586a486947694a384a964856476548273807343728742)) = box36647_12_gram15_run0 := by decide +kernel

private def box36647_12_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram15_run0.bind (run row36647Orientation.signs 8 0x53715341712031203298538785a682a69276438576945374986485648654765472547154708374928092937243729842874290a143a8538785a682a674969276a4654265a16586a486947694))).map Grid.toRows)
private def box36647_12_gram15_run8 : Option (Grid 11) := box36647_12_gram15_run8Rows.map Grid.ofRows
private theorem box36647_12_gram15_run8_eq : (box36647_12_gram15_run0.bind (run row36647Orientation.signs 8 0x53715341712031203298538785a682a69276438576945374986485648654765472547154708374928092937243729842874290a143a8538785a682a674969276a4654265a16586a486947694)) = box36647_12_gram15_run8 := by decide +kernel

private def box36647_12_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram15_run8.bind (run row36647Orientation.signs 8 0x53715341712031203298538785a682a69276438576945374986485648654765472547154708374928092937243729842874290a143a8538785a682a6))).map Grid.toRows)
private def box36647_12_gram15_run16 : Option (Grid 11) := box36647_12_gram15_run16Rows.map Grid.ofRows
private theorem box36647_12_gram15_run16_eq : (box36647_12_gram15_run8.bind (run row36647Orientation.signs 8 0x53715341712031203298538785a682a69276438576945374986485648654765472547154708374928092937243729842874290a143a8538785a682a6)) = box36647_12_gram15_run16 := by decide +kernel

private def box36647_12_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram15_run16.bind (run row36647Orientation.signs 8 0x53715341712031203298538785a682a692764385769453749864856486547654725471547083749280929372))).map Grid.toRows)
private def box36647_12_gram15_run24 : Option (Grid 11) := box36647_12_gram15_run24Rows.map Grid.ofRows
private theorem box36647_12_gram15_run24_eq : (box36647_12_gram15_run16.bind (run row36647Orientation.signs 8 0x53715341712031203298538785a682a692764385769453749864856486547654725471547083749280929372)) = box36647_12_gram15_run24 := by decide +kernel

private def box36647_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram15_run24.bind (run row36647Orientation.signs 8 0x53715341712031203298538785a682a6927643857694537498648564))).map Grid.toRows)
private def box36647_12_gram15_run32 : Option (Grid 11) := box36647_12_gram15_run32Rows.map Grid.ofRows
private theorem box36647_12_gram15_run32_eq : (box36647_12_gram15_run24.bind (run row36647Orientation.signs 8 0x53715341712031203298538785a682a6927643857694537498648564)) = box36647_12_gram15_run32 := by decide +kernel

private def box36647_12_gram15_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram15_run32.bind (run row36647Orientation.signs 6 0x537153417120312032985387))).map Grid.toRows)
private def box36647_12_gram15_run40 : Option (Grid 11) := box36647_12_gram15_run40Rows.map Grid.ofRows
private theorem box36647_12_gram15_run40_eq : (box36647_12_gram15_run32.bind (run row36647Orientation.signs 6 0x537153417120312032985387)) = box36647_12_gram15_run40 := by decide +kernel

private theorem box36647_12_gram15_run : box36647_12_gram14_left.bind (run row36647Orientation.signs 46 0x53715341712031203298538785a682a69276438576945374986485648654765472547154708374928092937243729842874290a143a8538785a682a674969276a4654265a16586a486947694a384a964856476548273807343728742) = box36647_12_gram15_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x53715341712031203298538785a682a69276438576945374986485648654765472547154708374928092937243729842874290a143a8538785a682a674969276a4654265a16586a486947694a384a964856476548273807343728742 box36647_12_gram15_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x53715341712031203298538785a682a69276438576945374986485648654765472547154708374928092937243729842874290a143a8538785a682a674969276a4654265a16586a486947694 box36647_12_gram15_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x53715341712031203298538785a682a69276438576945374986485648654765472547154708374928092937243729842874290a143a8538785a682a6 box36647_12_gram15_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x53715341712031203298538785a682a692764385769453749864856486547654725471547083749280929372 box36647_12_gram15_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x53715341712031203298538785a682a6927643857694537498648564 box36647_12_gram15_run32_eq (box36647_12_gram15_run40_eq)))))

def box36647_12_gram15 : Tree 11 := .close 46 0x53715341712031203298538785a682a69276438576945374986485648654765472547154708374928092937243729842874290a143a8538785a682a674969276a4654265a16586a486947694a384a964856476548273807343728742
private theorem box36647_12_gram15_checked : box36647_12_gram15.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram15_run (by decide +kernel)

private def box36647_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram14_right.bind (run row36647Orientation.signs 8 0x8073809290729842874290a170a1712082a9a984a964986492547254715470838273807374928092a06260529842874290a16051904150217496927686a582a5a765a4654265a16521657694a96495648564916476546154))).map Grid.toRows)
private def box36647_12_gram16_run0 : Option (Grid 11) := box36647_12_gram16_run0Rows.map Grid.ofRows
private theorem box36647_12_gram16_run0_eq : (box36647_12_gram14_right.bind (run row36647Orientation.signs 8 0x8073809290729842874290a170a1712082a9a984a964986492547254715470838273807374928092a06260529842874290a16051904150217496927686a582a5a765a4654265a16521657694a96495648564916476546154)) = box36647_12_gram16_run0 := by decide +kernel

private def box36647_12_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram16_run0.bind (run row36647Orientation.signs 8 0x8073809290729842874290a170a1712082a9a984a964986492547254715470838273807374928092a06260529842874290a16051904150217496927686a582a5a765a4654265a165))).map Grid.toRows)
private def box36647_12_gram16_run8 : Option (Grid 11) := box36647_12_gram16_run8Rows.map Grid.ofRows
private theorem box36647_12_gram16_run8_eq : (box36647_12_gram16_run0.bind (run row36647Orientation.signs 8 0x8073809290729842874290a170a1712082a9a984a964986492547254715470838273807374928092a06260529842874290a16051904150217496927686a582a5a765a4654265a165)) = box36647_12_gram16_run8 := by decide +kernel

private def box36647_12_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram16_run8.bind (run row36647Orientation.signs 8 0x8073809290729842874290a170a1712082a9a984a964986492547254715470838273807374928092a06260529842874290a1605190415021))).map Grid.toRows)
private def box36647_12_gram16_run16 : Option (Grid 11) := box36647_12_gram16_run16Rows.map Grid.ofRows
private theorem box36647_12_gram16_run16_eq : (box36647_12_gram16_run8.bind (run row36647Orientation.signs 8 0x8073809290729842874290a170a1712082a9a984a964986492547254715470838273807374928092a06260529842874290a1605190415021)) = box36647_12_gram16_run16 := by decide +kernel

private def box36647_12_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram16_run16.bind (run row36647Orientation.signs 8 0x8073809290729842874290a170a1712082a9a984a964986492547254715470838273807374928092))).map Grid.toRows)
private def box36647_12_gram16_run24 : Option (Grid 11) := box36647_12_gram16_run24Rows.map Grid.ofRows
private theorem box36647_12_gram16_run24_eq : (box36647_12_gram16_run16.bind (run row36647Orientation.signs 8 0x8073809290729842874290a170a1712082a9a984a964986492547254715470838273807374928092)) = box36647_12_gram16_run24 := by decide +kernel

private def box36647_12_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram16_run24.bind (run row36647Orientation.signs 8 0x8073809290729842874290a170a1712082a9a984a9649864))).map Grid.toRows)
private def box36647_12_gram16_run32 : Option (Grid 11) := box36647_12_gram16_run32Rows.map Grid.ofRows
private theorem box36647_12_gram16_run32_eq : (box36647_12_gram16_run24.bind (run row36647Orientation.signs 8 0x8073809290729842874290a170a1712082a9a984a9649864)) = box36647_12_gram16_run32 := by decide +kernel

private def box36647_12_gram16_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram16_run32.bind (run row36647Orientation.signs 4 0x8073809290729842))).map Grid.toRows)
private def box36647_12_gram16_run40 : Option (Grid 11) := box36647_12_gram16_run40Rows.map Grid.ofRows
private theorem box36647_12_gram16_run40_eq : (box36647_12_gram16_run32.bind (run row36647Orientation.signs 4 0x8073809290729842)) = box36647_12_gram16_run40 := by decide +kernel

private theorem box36647_12_gram16_run : box36647_12_gram14_right.bind (run row36647Orientation.signs 44 0x8073809290729842874290a170a1712082a9a984a964986492547254715470838273807374928092a06260529842874290a16051904150217496927686a582a5a765a4654265a16521657694a96495648564916476546154) = box36647_12_gram16_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x8073809290729842874290a170a1712082a9a984a964986492547254715470838273807374928092a06260529842874290a16051904150217496927686a582a5a765a4654265a16521657694a96495648564916476546154 box36647_12_gram16_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x8073809290729842874290a170a1712082a9a984a964986492547254715470838273807374928092a06260529842874290a16051904150217496927686a582a5a765a4654265a165 box36647_12_gram16_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x8073809290729842874290a170a1712082a9a984a964986492547254715470838273807374928092a06260529842874290a1605190415021 box36647_12_gram16_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x8073809290729842874290a170a1712082a9a984a964986492547254715470838273807374928092 box36647_12_gram16_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x8073809290729842874290a170a1712082a9a984a9649864 box36647_12_gram16_run32_eq (box36647_12_gram16_run40_eq)))))

def box36647_12_gram16 : Tree 11 := .close 44 0x8073809290729842874290a170a1712082a9a984a964986492547254715470838273807374928092a06260529842874290a16051904150217496927686a582a5a765a4654265a16521657694a96495648564916476546154
private theorem box36647_12_gram16_checked : box36647_12_gram16.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram16_run (by decide +kernel)

def box36647_12_gram14 : Tree 11 := .split 30 0x43a8a384725482737492437287427254749243a87254749272547492904185a682a686a492549154a0626052405150217495a4654265216595646154 4 6 (-187378836967209) box36647_12_gram15 box36647_12_gram16
private theorem box36647_12_gram14_checked : box36647_12_gram14.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram14_run box36647_12_gram14_left_eq box36647_12_gram14_right_eq box36647_12_gram15_checked box36647_12_gram16_checked

private def box36647_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram13_right.bind (run row36647Orientation.signs 8 0x72547492725474927254749290a1904186a4a96492549154a0626052405150217495a4654265a165216595646154))).map Grid.toRows)
private def box36647_12_gram17_run0 : Option (Grid 11) := box36647_12_gram17_run0Rows.map Grid.ofRows
private theorem box36647_12_gram17_run0_eq : (box36647_12_gram13_right.bind (run row36647Orientation.signs 8 0x72547492725474927254749290a1904186a4a96492549154a0626052405150217495a4654265a165216595646154)) = box36647_12_gram17_run0 := by decide +kernel

private def box36647_12_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram17_run0.bind (run row36647Orientation.signs 8 0x72547492725474927254749290a1904186a4a96492549154a06260524051))).map Grid.toRows)
private def box36647_12_gram17_run8 : Option (Grid 11) := box36647_12_gram17_run8Rows.map Grid.ofRows
private theorem box36647_12_gram17_run8_eq : (box36647_12_gram17_run0.bind (run row36647Orientation.signs 8 0x72547492725474927254749290a1904186a4a96492549154a06260524051)) = box36647_12_gram17_run8 := by decide +kernel

private def box36647_12_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram17_run8.bind (run row36647Orientation.signs 7 0x72547492725474927254749290a1))).map Grid.toRows)
private def box36647_12_gram17_run16 : Option (Grid 11) := box36647_12_gram17_run16Rows.map Grid.ofRows
private theorem box36647_12_gram17_run16_eq : (box36647_12_gram17_run8.bind (run row36647Orientation.signs 7 0x72547492725474927254749290a1)) = box36647_12_gram17_run16 := by decide +kernel

private theorem box36647_12_gram17_run : box36647_12_gram13_right.bind (run row36647Orientation.signs 23 0x72547492725474927254749290a1904186a4a96492549154a0626052405150217495a4654265a165216595646154) = box36647_12_gram17_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x72547492725474927254749290a1904186a4a96492549154a0626052405150217495a4654265a165216595646154 box36647_12_gram17_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x72547492725474927254749290a1904186a4a96492549154a06260524051 box36647_12_gram17_run8_eq (box36647_12_gram17_run16_eq))

private def box36647_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram17_run16 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram17_left : Option (Grid 11) := box36647_12_gram17_leftRows.map Grid.ofRows
private theorem box36647_12_gram17_left_eq : splitChild? row36647Orientation.signs box36647_12_gram17_run16 0 0 4 6 (-187378836967209) false = box36647_12_gram17_left := by decide +kernel

private def box36647_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram17_run16 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram17_right : Option (Grid 11) := box36647_12_gram17_rightRows.map Grid.ofRows
private theorem box36647_12_gram17_right_eq : splitChild? row36647Orientation.signs box36647_12_gram17_run16 0 0 4 6 (-187378836967209) true = box36647_12_gram17_right := by decide +kernel

private def box36647_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram17_left.bind (run row36647Orientation.signs 8 0x521050979574908370838073749280929382937290729842874290a170a1a75182a9a765a96498648654765492547254715470837492874282a980a985a6a46592654265a16586949574a964986495646154))).map Grid.toRows)
private def box36647_12_gram18_run0 : Option (Grid 11) := box36647_12_gram18_run0Rows.map Grid.ofRows
private theorem box36647_12_gram18_run0_eq : (box36647_12_gram17_left.bind (run row36647Orientation.signs 8 0x521050979574908370838073749280929382937290729842874290a170a1a75182a9a765a96498648654765492547254715470837492874282a980a985a6a46592654265a16586949574a964986495646154)) = box36647_12_gram18_run0 := by decide +kernel

private def box36647_12_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram18_run0.bind (run row36647Orientation.signs 8 0x521050979574908370838073749280929382937290729842874290a170a1a75182a9a765a96498648654765492547254715470837492874282a980a985a6a4659265))).map Grid.toRows)
private def box36647_12_gram18_run8 : Option (Grid 11) := box36647_12_gram18_run8Rows.map Grid.ofRows
private theorem box36647_12_gram18_run8_eq : (box36647_12_gram18_run0.bind (run row36647Orientation.signs 8 0x521050979574908370838073749280929382937290729842874290a170a1a75182a9a765a96498648654765492547254715470837492874282a980a985a6a4659265)) = box36647_12_gram18_run8 := by decide +kernel

private def box36647_12_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram18_run8.bind (run row36647Orientation.signs 8 0x521050979574908370838073749280929382937290729842874290a170a1a75182a9a765a964986486547654925472547154))).map Grid.toRows)
private def box36647_12_gram18_run16 : Option (Grid 11) := box36647_12_gram18_run16Rows.map Grid.ofRows
private theorem box36647_12_gram18_run16_eq : (box36647_12_gram18_run8.bind (run row36647Orientation.signs 8 0x521050979574908370838073749280929382937290729842874290a170a1a75182a9a765a964986486547654925472547154)) = box36647_12_gram18_run16 := by decide +kernel

private def box36647_12_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram18_run16.bind (run row36647Orientation.signs 8 0x521050979574908370838073749280929382937290729842874290a170a1a75182a9))).map Grid.toRows)
private def box36647_12_gram18_run24 : Option (Grid 11) := box36647_12_gram18_run24Rows.map Grid.ofRows
private theorem box36647_12_gram18_run24_eq : (box36647_12_gram18_run16.bind (run row36647Orientation.signs 8 0x521050979574908370838073749280929382937290729842874290a170a1a75182a9)) = box36647_12_gram18_run24 := by decide +kernel

private def box36647_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram18_run24.bind (run row36647Orientation.signs 8 0x521050979574908370838073749280929382))).map Grid.toRows)
private def box36647_12_gram18_run32 : Option (Grid 11) := box36647_12_gram18_run32Rows.map Grid.ofRows
private theorem box36647_12_gram18_run32_eq : (box36647_12_gram18_run24.bind (run row36647Orientation.signs 8 0x521050979574908370838073749280929382)) = box36647_12_gram18_run32 := by decide +kernel

private def box36647_12_gram18_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram18_run32.bind (run row36647Orientation.signs 1 0x5210))).map Grid.toRows)
private def box36647_12_gram18_run40 : Option (Grid 11) := box36647_12_gram18_run40Rows.map Grid.ofRows
private theorem box36647_12_gram18_run40_eq : (box36647_12_gram18_run32.bind (run row36647Orientation.signs 1 0x5210)) = box36647_12_gram18_run40 := by decide +kernel

private theorem box36647_12_gram18_run : box36647_12_gram17_left.bind (run row36647Orientation.signs 41 0x521050979574908370838073749280929382937290729842874290a170a1a75182a9a765a96498648654765492547254715470837492874282a980a985a6a46592654265a16586949574a964986495646154) = box36647_12_gram18_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x521050979574908370838073749280929382937290729842874290a170a1a75182a9a765a96498648654765492547254715470837492874282a980a985a6a46592654265a16586949574a964986495646154 box36647_12_gram18_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x521050979574908370838073749280929382937290729842874290a170a1a75182a9a765a96498648654765492547254715470837492874282a980a985a6a4659265 box36647_12_gram18_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x521050979574908370838073749280929382937290729842874290a170a1a75182a9a765a964986486547654925472547154 box36647_12_gram18_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x521050979574908370838073749280929382937290729842874290a170a1a75182a9 box36647_12_gram18_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x521050979574908370838073749280929382 box36647_12_gram18_run32_eq (box36647_12_gram18_run40_eq)))))

def box36647_12_gram18 : Tree 11 := .close 41 0x521050979574908370838073749280929382937290729842874290a170a1a75182a9a765a96498648654765492547254715470837492874282a980a985a6a46592654265a16586949574a964986495646154
private theorem box36647_12_gram18_checked : box36647_12_gram18.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram18_run (by decide +kernel)

private def box36647_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram17_right.bind (run row36647Orientation.signs 8 0x40755074708340838073749280924382907240729842874290a170a1a7513270712082a943a87496a765a9649864765492547254715470837492a062605287426051502182a980a97496a46592654265a165216586a49574a964986495647654725461547492))).map Grid.toRows)
private def box36647_12_gram19_run0 : Option (Grid 11) := box36647_12_gram19_run0Rows.map Grid.ofRows
private theorem box36647_12_gram19_run0_eq : (box36647_12_gram17_right.bind (run row36647Orientation.signs 8 0x40755074708340838073749280924382907240729842874290a170a1a7513270712082a943a87496a765a9649864765492547254715470837492a062605287426051502182a980a97496a46592654265a165216586a49574a964986495647654725461547492)) = box36647_12_gram19_run0 := by decide +kernel

private def box36647_12_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram19_run0.bind (run row36647Orientation.signs 8 0x40755074708340838073749280924382907240729842874290a170a1a7513270712082a943a87496a765a9649864765492547254715470837492a062605287426051502182a980a97496a46592654265a165216586a4))).map Grid.toRows)
private def box36647_12_gram19_run8 : Option (Grid 11) := box36647_12_gram19_run8Rows.map Grid.ofRows
private theorem box36647_12_gram19_run8_eq : (box36647_12_gram19_run0.bind (run row36647Orientation.signs 8 0x40755074708340838073749280924382907240729842874290a170a1a7513270712082a943a87496a765a9649864765492547254715470837492a062605287426051502182a980a97496a46592654265a165216586a4)) = box36647_12_gram19_run8 := by decide +kernel

private def box36647_12_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram19_run8.bind (run row36647Orientation.signs 8 0x40755074708340838073749280924382907240729842874290a170a1a7513270712082a943a87496a765a9649864765492547254715470837492a062605287426051502182a9))).map Grid.toRows)
private def box36647_12_gram19_run16 : Option (Grid 11) := box36647_12_gram19_run16Rows.map Grid.ofRows
private theorem box36647_12_gram19_run16_eq : (box36647_12_gram19_run8.bind (run row36647Orientation.signs 8 0x40755074708340838073749280924382907240729842874290a170a1a7513270712082a943a87496a765a9649864765492547254715470837492a062605287426051502182a9)) = box36647_12_gram19_run16 := by decide +kernel

private def box36647_12_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram19_run16.bind (run row36647Orientation.signs 8 0x40755074708340838073749280924382907240729842874290a170a1a7513270712082a943a87496a765a96498647654925472547154))).map Grid.toRows)
private def box36647_12_gram19_run24 : Option (Grid 11) := box36647_12_gram19_run24Rows.map Grid.ofRows
private theorem box36647_12_gram19_run24_eq : (box36647_12_gram19_run16.bind (run row36647Orientation.signs 8 0x40755074708340838073749280924382907240729842874290a170a1a7513270712082a943a87496a765a96498647654925472547154)) = box36647_12_gram19_run24 := by decide +kernel

private def box36647_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram19_run24.bind (run row36647Orientation.signs 8 0x40755074708340838073749280924382907240729842874290a170a1a7513270712082a943a8))).map Grid.toRows)
private def box36647_12_gram19_run32 : Option (Grid 11) := box36647_12_gram19_run32Rows.map Grid.ofRows
private theorem box36647_12_gram19_run32_eq : (box36647_12_gram19_run24.bind (run row36647Orientation.signs 8 0x40755074708340838073749280924382907240729842874290a170a1a7513270712082a943a8)) = box36647_12_gram19_run32 := by decide +kernel

private def box36647_12_gram19_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram19_run32.bind (run row36647Orientation.signs 8 0x40755074708340838073749280924382907240729842))).map Grid.toRows)
private def box36647_12_gram19_run40 : Option (Grid 11) := box36647_12_gram19_run40Rows.map Grid.ofRows
private theorem box36647_12_gram19_run40_eq : (box36647_12_gram19_run32.bind (run row36647Orientation.signs 8 0x40755074708340838073749280924382907240729842)) = box36647_12_gram19_run40 := by decide +kernel

private def box36647_12_gram19_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram19_run40.bind (run row36647Orientation.signs 3 0x407550747083))).map Grid.toRows)
private def box36647_12_gram19_run48 : Option (Grid 11) := box36647_12_gram19_run48Rows.map Grid.ofRows
private theorem box36647_12_gram19_run48_eq : (box36647_12_gram19_run40.bind (run row36647Orientation.signs 3 0x407550747083)) = box36647_12_gram19_run48 := by decide +kernel

private theorem box36647_12_gram19_run : box36647_12_gram17_right.bind (run row36647Orientation.signs 51 0x40755074708340838073749280924382907240729842874290a170a1a7513270712082a943a87496a765a9649864765492547254715470837492a062605287426051502182a980a97496a46592654265a165216586a49574a964986495647654725461547492) = box36647_12_gram19_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x40755074708340838073749280924382907240729842874290a170a1a7513270712082a943a87496a765a9649864765492547254715470837492a062605287426051502182a980a97496a46592654265a165216586a49574a964986495647654725461547492 box36647_12_gram19_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x40755074708340838073749280924382907240729842874290a170a1a7513270712082a943a87496a765a9649864765492547254715470837492a062605287426051502182a980a97496a46592654265a165216586a4 box36647_12_gram19_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x40755074708340838073749280924382907240729842874290a170a1a7513270712082a943a87496a765a9649864765492547254715470837492a062605287426051502182a9 box36647_12_gram19_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x40755074708340838073749280924382907240729842874290a170a1a7513270712082a943a87496a765a96498647654925472547154 box36647_12_gram19_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x40755074708340838073749280924382907240729842874290a170a1a7513270712082a943a8 box36647_12_gram19_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x40755074708340838073749280924382907240729842 box36647_12_gram19_run40_eq (box36647_12_gram19_run48_eq))))))

def box36647_12_gram19 : Tree 11 := .close 51 0x40755074708340838073749280924382907240729842874290a170a1a7513270712082a943a87496a765a9649864765492547254715470837492a062605287426051502182a980a97496a46592654265a165216586a49574a964986495647654725461547492
private theorem box36647_12_gram19_checked : box36647_12_gram19.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram19_run (by decide +kernel)

def box36647_12_gram17 : Tree 11 := .split 23 0x72547492725474927254749290a1904186a4a96492549154a0626052405150217495a4654265a165216595646154 4 6 (-187378836967209) box36647_12_gram18 box36647_12_gram19
private theorem box36647_12_gram17_checked : box36647_12_gram17.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram17_run box36647_12_gram17_left_eq box36647_12_gram17_right_eq box36647_12_gram18_checked box36647_12_gram19_checked

def box36647_12_gram13 : Tree 11 := .split 1 0x8694 4 5 (38253123114217) box36647_12_gram14 box36647_12_gram17
private theorem box36647_12_gram13_checked : box36647_12_gram13.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram13_run box36647_12_gram13_left_eq box36647_12_gram13_right_eq box36647_12_gram14_checked box36647_12_gram17_checked

private def box36647_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram12_right.bind (run row36647Orientation.signs 8 0x7496765476927496765472547496986476547692749282a6749586a49254a46542658194956491646154))).map Grid.toRows)
private def box36647_12_gram20_run0 : Option (Grid 11) := box36647_12_gram20_run0Rows.map Grid.ofRows
private theorem box36647_12_gram20_run0_eq : (box36647_12_gram12_right.bind (run row36647Orientation.signs 8 0x7496765476927496765472547496986476547692749282a6749586a49254a46542658194956491646154)) = box36647_12_gram20_run0 := by decide +kernel

private def box36647_12_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram20_run0.bind (run row36647Orientation.signs 8 0x7496765476927496765472547496986476547692749282a67495))).map Grid.toRows)
private def box36647_12_gram20_run8 : Option (Grid 11) := box36647_12_gram20_run8Rows.map Grid.ofRows
private theorem box36647_12_gram20_run8_eq : (box36647_12_gram20_run0.bind (run row36647Orientation.signs 8 0x7496765476927496765472547496986476547692749282a67495)) = box36647_12_gram20_run8 := by decide +kernel

private def box36647_12_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram20_run8.bind (run row36647Orientation.signs 5 0x74967654769274967654))).map Grid.toRows)
private def box36647_12_gram20_run16 : Option (Grid 11) := box36647_12_gram20_run16Rows.map Grid.ofRows
private theorem box36647_12_gram20_run16_eq : (box36647_12_gram20_run8.bind (run row36647Orientation.signs 5 0x74967654769274967654)) = box36647_12_gram20_run16 := by decide +kernel

private theorem box36647_12_gram20_run : box36647_12_gram12_right.bind (run row36647Orientation.signs 21 0x7496765476927496765472547496986476547692749282a6749586a49254a46542658194956491646154) = box36647_12_gram20_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x7496765476927496765472547496986476547692749282a6749586a49254a46542658194956491646154 box36647_12_gram20_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x7496765476927496765472547496986476547692749282a67495 box36647_12_gram20_run8_eq (box36647_12_gram20_run16_eq))

private def box36647_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram20_run16 0 0 4 5 (38253123114217) false).map Grid.toRows)
private def box36647_12_gram20_left : Option (Grid 11) := box36647_12_gram20_leftRows.map Grid.ofRows
private theorem box36647_12_gram20_left_eq : splitChild? row36647Orientation.signs box36647_12_gram20_run16 0 0 4 5 (38253123114217) false = box36647_12_gram20_left := by decide +kernel

private def box36647_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram20_run16 0 0 4 5 (38253123114217) true).map Grid.toRows)
private def box36647_12_gram20_right : Option (Grid 11) := box36647_12_gram20_rightRows.map Grid.ofRows
private theorem box36647_12_gram20_right_eq : splitChild? row36647Orientation.signs box36647_12_gram20_run16 0 0 4 5 (38253123114217) true = box36647_12_gram20_right := by decide +kernel

private def box36647_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram20_left.bind (run row36647Orientation.signs 8 0x7043438270824372807240728732408181a082708120321082a980a9a09831a7a765a38476547154708382738073749243729842874270a1a7513270312082a980a943a8a765a384986476547254715474924372a06270a160a19041a76586a48194a964765492547254915471547492a06260524051502143a8a4654265a165216595649254725461544251))).map Grid.toRows)
private def box36647_12_gram21_run0 : Option (Grid 11) := box36647_12_gram21_run0Rows.map Grid.ofRows
private theorem box36647_12_gram21_run0_eq : (box36647_12_gram20_left.bind (run row36647Orientation.signs 8 0x7043438270824372807240728732408181a082708120321082a980a9a09831a7a765a38476547154708382738073749243729842874270a1a7513270312082a980a943a8a765a384986476547254715474924372a06270a160a19041a76586a48194a964765492547254915471547492a06260524051502143a8a4654265a165216595649254725461544251)) = box36647_12_gram21_run0 := by decide +kernel

private def box36647_12_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram21_run0.bind (run row36647Orientation.signs 8 0x7043438270824372807240728732408181a082708120321082a980a9a09831a7a765a38476547154708382738073749243729842874270a1a7513270312082a980a943a8a765a384986476547254715474924372a06270a160a19041a76586a48194a964765492547254915471547492a06260524051502143a8a465))).map Grid.toRows)
private def box36647_12_gram21_run8 : Option (Grid 11) := box36647_12_gram21_run8Rows.map Grid.ofRows
private theorem box36647_12_gram21_run8_eq : (box36647_12_gram21_run0.bind (run row36647Orientation.signs 8 0x7043438270824372807240728732408181a082708120321082a980a9a09831a7a765a38476547154708382738073749243729842874270a1a7513270312082a980a943a8a765a384986476547254715474924372a06270a160a19041a76586a48194a964765492547254915471547492a06260524051502143a8a465)) = box36647_12_gram21_run8 := by decide +kernel

private def box36647_12_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram21_run8.bind (run row36647Orientation.signs 8 0x7043438270824372807240728732408181a082708120321082a980a9a09831a7a765a38476547154708382738073749243729842874270a1a7513270312082a980a943a8a765a384986476547254715474924372a06270a160a19041a76586a48194a9647654925472549154))).map Grid.toRows)
private def box36647_12_gram21_run16 : Option (Grid 11) := box36647_12_gram21_run16Rows.map Grid.ofRows
private theorem box36647_12_gram21_run16_eq : (box36647_12_gram21_run8.bind (run row36647Orientation.signs 8 0x7043438270824372807240728732408181a082708120321082a980a9a09831a7a765a38476547154708382738073749243729842874270a1a7513270312082a980a943a8a765a384986476547254715474924372a06270a160a19041a76586a48194a9647654925472549154)) = box36647_12_gram21_run16 := by decide +kernel

private def box36647_12_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram21_run16.bind (run row36647Orientation.signs 8 0x7043438270824372807240728732408181a082708120321082a980a9a09831a7a765a38476547154708382738073749243729842874270a1a7513270312082a980a943a8a765a384986476547254715474924372a06270a160a19041))).map Grid.toRows)
private def box36647_12_gram21_run24 : Option (Grid 11) := box36647_12_gram21_run24Rows.map Grid.ofRows
private theorem box36647_12_gram21_run24_eq : (box36647_12_gram21_run16.bind (run row36647Orientation.signs 8 0x7043438270824372807240728732408181a082708120321082a980a9a09831a7a765a38476547154708382738073749243729842874270a1a7513270312082a980a943a8a765a384986476547254715474924372a06270a160a19041)) = box36647_12_gram21_run24 := by decide +kernel

private def box36647_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram21_run24.bind (run row36647Orientation.signs 8 0x7043438270824372807240728732408181a082708120321082a980a9a09831a7a765a38476547154708382738073749243729842874270a1a7513270312082a980a943a8a765a38498647654))).map Grid.toRows)
private def box36647_12_gram21_run32 : Option (Grid 11) := box36647_12_gram21_run32Rows.map Grid.ofRows
private theorem box36647_12_gram21_run32_eq : (box36647_12_gram21_run24.bind (run row36647Orientation.signs 8 0x7043438270824372807240728732408181a082708120321082a980a9a09831a7a765a38476547154708382738073749243729842874270a1a7513270312082a980a943a8a765a38498647654)) = box36647_12_gram21_run32 := by decide +kernel

private def box36647_12_gram21_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram21_run32.bind (run row36647Orientation.signs 8 0x7043438270824372807240728732408181a082708120321082a980a9a09831a7a765a38476547154708382738073749243729842874270a1a7513270))).map Grid.toRows)
private def box36647_12_gram21_run40 : Option (Grid 11) := box36647_12_gram21_run40Rows.map Grid.ofRows
private theorem box36647_12_gram21_run40_eq : (box36647_12_gram21_run32.bind (run row36647Orientation.signs 8 0x7043438270824372807240728732408181a082708120321082a980a9a09831a7a765a38476547154708382738073749243729842874270a1a7513270)) = box36647_12_gram21_run40 := by decide +kernel

private def box36647_12_gram21_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram21_run40.bind (run row36647Orientation.signs 8 0x7043438270824372807240728732408181a082708120321082a980a9a09831a7a765a3847654715470838273))).map Grid.toRows)
private def box36647_12_gram21_run48 : Option (Grid 11) := box36647_12_gram21_run48Rows.map Grid.ofRows
private theorem box36647_12_gram21_run48_eq : (box36647_12_gram21_run40.bind (run row36647Orientation.signs 8 0x7043438270824372807240728732408181a082708120321082a980a9a09831a7a765a3847654715470838273)) = box36647_12_gram21_run48 := by decide +kernel

private def box36647_12_gram21_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram21_run48.bind (run row36647Orientation.signs 8 0x7043438270824372807240728732408181a082708120321082a980a9))).map Grid.toRows)
private def box36647_12_gram21_run56 : Option (Grid 11) := box36647_12_gram21_run56Rows.map Grid.ofRows
private theorem box36647_12_gram21_run56_eq : (box36647_12_gram21_run48.bind (run row36647Orientation.signs 8 0x7043438270824372807240728732408181a082708120321082a980a9)) = box36647_12_gram21_run56 := by decide +kernel

private def box36647_12_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram21_run56.bind (run row36647Orientation.signs 6 0x704343827082437280724072))).map Grid.toRows)
private def box36647_12_gram21_run64 : Option (Grid 11) := box36647_12_gram21_run64Rows.map Grid.ofRows
private theorem box36647_12_gram21_run64_eq : (box36647_12_gram21_run56.bind (run row36647Orientation.signs 6 0x704343827082437280724072)) = box36647_12_gram21_run64 := by decide +kernel

private theorem box36647_12_gram21_run : box36647_12_gram20_left.bind (run row36647Orientation.signs 70 0x7043438270824372807240728732408181a082708120321082a980a9a09831a7a765a38476547154708382738073749243729842874270a1a7513270312082a980a943a8a765a384986476547254715474924372a06270a160a19041a76586a48194a964765492547254915471547492a06260524051502143a8a4654265a165216595649254725461544251) = box36647_12_gram21_run64 :=
  run_from_eq row36647Orientation.signs 8 62 0x7043438270824372807240728732408181a082708120321082a980a9a09831a7a765a38476547154708382738073749243729842874270a1a7513270312082a980a943a8a765a384986476547254715474924372a06270a160a19041a76586a48194a964765492547254915471547492a06260524051502143a8a4654265a165216595649254725461544251 box36647_12_gram21_run0_eq (run_from_eq row36647Orientation.signs 8 54 0x7043438270824372807240728732408181a082708120321082a980a9a09831a7a765a38476547154708382738073749243729842874270a1a7513270312082a980a943a8a765a384986476547254715474924372a06270a160a19041a76586a48194a964765492547254915471547492a06260524051502143a8a465 box36647_12_gram21_run8_eq (run_from_eq row36647Orientation.signs 8 46 0x7043438270824372807240728732408181a082708120321082a980a9a09831a7a765a38476547154708382738073749243729842874270a1a7513270312082a980a943a8a765a384986476547254715474924372a06270a160a19041a76586a48194a9647654925472549154 box36647_12_gram21_run16_eq (run_from_eq row36647Orientation.signs 8 38 0x7043438270824372807240728732408181a082708120321082a980a9a09831a7a765a38476547154708382738073749243729842874270a1a7513270312082a980a943a8a765a384986476547254715474924372a06270a160a19041 box36647_12_gram21_run24_eq (run_from_eq row36647Orientation.signs 8 30 0x7043438270824372807240728732408181a082708120321082a980a9a09831a7a765a38476547154708382738073749243729842874270a1a7513270312082a980a943a8a765a38498647654 box36647_12_gram21_run32_eq (run_from_eq row36647Orientation.signs 8 22 0x7043438270824372807240728732408181a082708120321082a980a9a09831a7a765a38476547154708382738073749243729842874270a1a7513270 box36647_12_gram21_run40_eq (run_from_eq row36647Orientation.signs 8 14 0x7043438270824372807240728732408181a082708120321082a980a9a09831a7a765a3847654715470838273 box36647_12_gram21_run48_eq (run_from_eq row36647Orientation.signs 8 6 0x7043438270824372807240728732408181a082708120321082a980a9 box36647_12_gram21_run56_eq (box36647_12_gram21_run64_eq))))))))

def box36647_12_gram21 : Tree 11 := .close 70 0x7043438270824372807240728732408181a082708120321082a980a9a09831a7a765a38476547154708382738073749243729842874270a1a7513270312082a980a943a8a765a384986476547254715474924372a06270a160a19041a76586a48194a964765492547254915471547492a06260524051502143a8a4654265a165216595649254725461544251
private theorem box36647_12_gram21_checked : box36647_12_gram21.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram21_run (by decide +kernel)

private def box36647_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram20_right.bind (run row36647Orientation.signs 8 0x8073874270424081804181a08120821082a980a940a8a09880737492a0629842874290a170a160a1904182a9a765a964926476549254725471547492a062a4526052605140515021a4654265a165216595649254725461544251))).map Grid.toRows)
private def box36647_12_gram22_run0 : Option (Grid 11) := box36647_12_gram22_run0Rows.map Grid.ofRows
private theorem box36647_12_gram22_run0_eq : (box36647_12_gram20_right.bind (run row36647Orientation.signs 8 0x8073874270424081804181a08120821082a980a940a8a09880737492a0629842874290a170a160a1904182a9a765a964926476549254725471547492a062a4526052605140515021a4654265a165216595649254725461544251)) = box36647_12_gram22_run0 := by decide +kernel

private def box36647_12_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram22_run0.bind (run row36647Orientation.signs 8 0x8073874270424081804181a08120821082a980a940a8a09880737492a0629842874290a170a160a1904182a9a765a964926476549254725471547492a062a4526052605140515021a465))).map Grid.toRows)
private def box36647_12_gram22_run8 : Option (Grid 11) := box36647_12_gram22_run8Rows.map Grid.ofRows
private theorem box36647_12_gram22_run8_eq : (box36647_12_gram22_run0.bind (run row36647Orientation.signs 8 0x8073874270424081804181a08120821082a980a940a8a09880737492a0629842874290a170a160a1904182a9a765a964926476549254725471547492a062a4526052605140515021a465)) = box36647_12_gram22_run8 := by decide +kernel

private def box36647_12_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram22_run8.bind (run row36647Orientation.signs 8 0x8073874270424081804181a08120821082a980a940a8a09880737492a0629842874290a170a160a1904182a9a765a96492647654925472547154))).map Grid.toRows)
private def box36647_12_gram22_run16 : Option (Grid 11) := box36647_12_gram22_run16Rows.map Grid.ofRows
private theorem box36647_12_gram22_run16_eq : (box36647_12_gram22_run8.bind (run row36647Orientation.signs 8 0x8073874270424081804181a08120821082a980a940a8a09880737492a0629842874290a170a160a1904182a9a765a96492647654925472547154)) = box36647_12_gram22_run16 := by decide +kernel

private def box36647_12_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram22_run16.bind (run row36647Orientation.signs 8 0x8073874270424081804181a08120821082a980a940a8a09880737492a0629842874290a170a160a19041))).map Grid.toRows)
private def box36647_12_gram22_run24 : Option (Grid 11) := box36647_12_gram22_run24Rows.map Grid.ofRows
private theorem box36647_12_gram22_run24_eq : (box36647_12_gram22_run16.bind (run row36647Orientation.signs 8 0x8073874270424081804181a08120821082a980a940a8a09880737492a0629842874290a170a160a19041)) = box36647_12_gram22_run24 := by decide +kernel

private def box36647_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram22_run24.bind (run row36647Orientation.signs 8 0x8073874270424081804181a08120821082a980a940a8a0988073))).map Grid.toRows)
private def box36647_12_gram22_run32 : Option (Grid 11) := box36647_12_gram22_run32Rows.map Grid.ofRows
private theorem box36647_12_gram22_run32_eq : (box36647_12_gram22_run24.bind (run row36647Orientation.signs 8 0x8073874270424081804181a08120821082a980a940a8a0988073)) = box36647_12_gram22_run32 := by decide +kernel

private def box36647_12_gram22_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram22_run32.bind (run row36647Orientation.signs 5 0x80738742704240818041))).map Grid.toRows)
private def box36647_12_gram22_run40 : Option (Grid 11) := box36647_12_gram22_run40Rows.map Grid.ofRows
private theorem box36647_12_gram22_run40_eq : (box36647_12_gram22_run32.bind (run row36647Orientation.signs 5 0x80738742704240818041)) = box36647_12_gram22_run40 := by decide +kernel

private theorem box36647_12_gram22_run : box36647_12_gram20_right.bind (run row36647Orientation.signs 45 0x8073874270424081804181a08120821082a980a940a8a09880737492a0629842874290a170a160a1904182a9a765a964926476549254725471547492a062a4526052605140515021a4654265a165216595649254725461544251) = box36647_12_gram22_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x8073874270424081804181a08120821082a980a940a8a09880737492a0629842874290a170a160a1904182a9a765a964926476549254725471547492a062a4526052605140515021a4654265a165216595649254725461544251 box36647_12_gram22_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x8073874270424081804181a08120821082a980a940a8a09880737492a0629842874290a170a160a1904182a9a765a964926476549254725471547492a062a4526052605140515021a465 box36647_12_gram22_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x8073874270424081804181a08120821082a980a940a8a09880737492a0629842874290a170a160a1904182a9a765a96492647654925472547154 box36647_12_gram22_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x8073874270424081804181a08120821082a980a940a8a09880737492a0629842874290a170a160a19041 box36647_12_gram22_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x8073874270424081804181a08120821082a980a940a8a0988073 box36647_12_gram22_run32_eq (box36647_12_gram22_run40_eq)))))

def box36647_12_gram22 : Tree 11 := .close 45 0x8073874270424081804181a08120821082a980a940a8a09880737492a0629842874290a170a160a1904182a9a765a964926476549254725471547492a062a4526052605140515021a4654265a165216595649254725461544251
private theorem box36647_12_gram22_checked : box36647_12_gram22.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram22_run (by decide +kernel)

def box36647_12_gram20 : Tree 11 := .split 21 0x7496765476927496765472547496986476547692749282a6749586a49254a46542658194956491646154 4 5 (38253123114217) box36647_12_gram21 box36647_12_gram22
private theorem box36647_12_gram20_checked : box36647_12_gram20.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram20_run box36647_12_gram20_left_eq box36647_12_gram20_right_eq box36647_12_gram21_checked box36647_12_gram22_checked

def box36647_12_gram12 : Tree 11 := .split 8 0x915465a2a452a2654265956465a24251 4 6 (-174951694146126) box36647_12_gram13 box36647_12_gram20
private theorem box36647_12_gram12_checked : box36647_12_gram12.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram12_run box36647_12_gram12_left_eq box36647_12_gram12_right_eq box36647_12_gram13_checked box36647_12_gram20_checked

def box36647_12_gram6 : Tree 11 := .split 14 0xa26565a2a2654265216565a221a6a2656194915465a261a5a2659564 4 5 (25825980293135) box36647_12_gram7 box36647_12_gram12
theorem box36647_12_gram6_checked : box36647_12_gram6.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram6_run box36647_12_gram6_left_eq box36647_12_gram6_right_eq box36647_12_gram7_checked box36647_12_gram12_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
