module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds

/-! # Gram checks for row 36647 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_4_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram209_right.bind (run row36647Orientation.signs 7 0x5062605250626052927650627652))).map Grid.toRows)
private def box36647_4_gram253_run0 : Option (Grid 11) := box36647_4_gram253_run0Rows.map Grid.ofRows
private theorem box36647_4_gram253_run0_eq : (box36647_4_gram209_right.bind (run row36647Orientation.signs 7 0x5062605250626052927650627652)) = box36647_4_gram253_run0 := by decide +kernel

private theorem box36647_4_gram253_run : box36647_4_gram209_right.bind (run row36647Orientation.signs 7 0x5062605250626052927650627652) = box36647_4_gram253_run0 :=
  box36647_4_gram253_run0_eq

private def box36647_4_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram253_run0 0 0 4 5 (68207780939866) false).map Grid.toRows)
private def box36647_4_gram253_left : Option (Grid 11) := box36647_4_gram253_leftRows.map Grid.ofRows
private theorem box36647_4_gram253_left_eq : splitChild? row36647Orientation.signs box36647_4_gram253_run0 0 0 4 5 (68207780939866) false = box36647_4_gram253_left := by decide +kernel

private def box36647_4_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram253_run0 0 0 4 5 (68207780939866) true).map Grid.toRows)
private def box36647_4_gram253_right : Option (Grid 11) := box36647_4_gram253_rightRows.map Grid.ofRows
private theorem box36647_4_gram253_right_eq : splitChild? row36647Orientation.signs box36647_4_gram253_run0 0 0 4 5 (68207780939866) true = box36647_4_gram253_right := by decide +kernel

private def box36647_4_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram253_left.bind (run row36647Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36647_4_gram254_run0 : Option (Grid 11) := box36647_4_gram254_run0Rows.map Grid.ofRows
private theorem box36647_4_gram254_run0_eq : (box36647_4_gram253_left.bind (run row36647Orientation.signs 1 0x4051)) = box36647_4_gram254_run0 := by decide +kernel

private theorem box36647_4_gram254_run : box36647_4_gram253_left.bind (run row36647Orientation.signs 1 0x4051) = box36647_4_gram254_run0 :=
  box36647_4_gram254_run0_eq

private def box36647_4_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram254_run0 0 0 5 6 (170735203596235) false).map Grid.toRows)
private def box36647_4_gram254_left : Option (Grid 11) := box36647_4_gram254_leftRows.map Grid.ofRows
private theorem box36647_4_gram254_left_eq : splitChild? row36647Orientation.signs box36647_4_gram254_run0 0 0 5 6 (170735203596235) false = box36647_4_gram254_left := by decide +kernel

private def box36647_4_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram254_run0 0 0 5 6 (170735203596235) true).map Grid.toRows)
private def box36647_4_gram254_right : Option (Grid 11) := box36647_4_gram254_rightRows.map Grid.ofRows
private theorem box36647_4_gram254_right_eq : splitChild? row36647Orientation.signs box36647_4_gram254_run0 0 0 5 6 (170735203596235) true = box36647_4_gram254_right := by decide +kernel

private def box36647_4_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram254_left.bind (run row36647Orientation.signs 4 0x6152425121a5a265))).map Grid.toRows)
private def box36647_4_gram255_run0 : Option (Grid 11) := box36647_4_gram255_run0Rows.map Grid.ofRows
private theorem box36647_4_gram255_run0_eq : (box36647_4_gram254_left.bind (run row36647Orientation.signs 4 0x6152425121a5a265)) = box36647_4_gram255_run0 := by decide +kernel

private theorem box36647_4_gram255_run : box36647_4_gram254_left.bind (run row36647Orientation.signs 4 0x6152425121a5a265) = box36647_4_gram255_run0 :=
  box36647_4_gram255_run0_eq

private def box36647_4_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram255_run0 0 0 4 6 (-170735203596236) false).map Grid.toRows)
private def box36647_4_gram255_left : Option (Grid 11) := box36647_4_gram255_leftRows.map Grid.ofRows
private theorem box36647_4_gram255_left_eq : splitChild? row36647Orientation.signs box36647_4_gram255_run0 0 0 4 6 (-170735203596236) false = box36647_4_gram255_left := by decide +kernel

private def box36647_4_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram255_run0 0 0 4 6 (-170735203596236) true).map Grid.toRows)
private def box36647_4_gram255_right : Option (Grid 11) := box36647_4_gram255_rightRows.map Grid.ofRows
private theorem box36647_4_gram255_right_eq : splitChild? row36647Orientation.signs box36647_4_gram255_run0 0 0 4 6 (-170735203596236) true = box36647_4_gram255_right := by decide +kernel

private def box36647_4_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram255_left.bind (run row36647Orientation.signs 8 0x429692a1a9649864915482a6a49686949564))).map Grid.toRows)
private def box36647_4_gram256_run0 : Option (Grid 11) := box36647_4_gram256_run0Rows.map Grid.ofRows
private theorem box36647_4_gram256_run0_eq : (box36647_4_gram255_left.bind (run row36647Orientation.signs 8 0x429692a1a9649864915482a6a49686949564)) = box36647_4_gram256_run0 := by decide +kernel

private def box36647_4_gram256_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram256_run0.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_4_gram256_run8 : Option (Grid 11) := box36647_4_gram256_run8Rows.map Grid.ofRows
private theorem box36647_4_gram256_run8_eq : (box36647_4_gram256_run0.bind (run row36647Orientation.signs 1 0x4296)) = box36647_4_gram256_run8 := by decide +kernel

private theorem box36647_4_gram256_run : box36647_4_gram255_left.bind (run row36647Orientation.signs 9 0x429692a1a9649864915482a6a49686949564) = box36647_4_gram256_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x429692a1a9649864915482a6a49686949564 box36647_4_gram256_run0_eq (box36647_4_gram256_run8_eq)

private def box36647_4_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram256_run8 0 0 4 5 (55391853107820) false).map Grid.toRows)
private def box36647_4_gram256_left : Option (Grid 11) := box36647_4_gram256_leftRows.map Grid.ofRows
private theorem box36647_4_gram256_left_eq : splitChild? row36647Orientation.signs box36647_4_gram256_run8 0 0 4 5 (55391853107820) false = box36647_4_gram256_left := by decide +kernel

private def box36647_4_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram256_run8 0 0 4 5 (55391853107820) true).map Grid.toRows)
private def box36647_4_gram256_right : Option (Grid 11) := box36647_4_gram256_rightRows.map Grid.ofRows
private theorem box36647_4_gram256_right_eq : splitChild? row36647Orientation.signs box36647_4_gram256_run8 0 0 4 5 (55391853107820) true = box36647_4_gram256_right := by decide +kernel

private def box36647_4_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram256_left.bind (run row36647Orientation.signs 8 0x80528542504250418240821085a982a94296408598549254815480549562408140518041502185a981a9429698549254915421549562954292a1a96185a9429698549254915495626152854292a1a96182a94296619492549154215495626152954292a1a961425121a942966194915492a1a961619495649154))).map Grid.toRows)
private def box36647_4_gram257_run0 : Option (Grid 11) := box36647_4_gram257_run0Rows.map Grid.ofRows
private theorem box36647_4_gram257_run0_eq : (box36647_4_gram256_left.bind (run row36647Orientation.signs 8 0x80528542504250418240821085a982a94296408598549254815480549562408140518041502185a981a9429698549254915421549562954292a1a96185a9429698549254915495626152854292a1a96182a94296619492549154215495626152954292a1a961425121a942966194915492a1a961619495649154)) = box36647_4_gram257_run0 := by decide +kernel

private def box36647_4_gram257_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram257_run0.bind (run row36647Orientation.signs 8 0x80528542504250418240821085a982a94296408598549254815480549562408140518041502185a981a9429698549254915421549562954292a1a96185a9429698549254915495626152854292a1a96182a94296619492549154215495626152954292a1a961425121a9))).map Grid.toRows)
private def box36647_4_gram257_run8 : Option (Grid 11) := box36647_4_gram257_run8Rows.map Grid.ofRows
private theorem box36647_4_gram257_run8_eq : (box36647_4_gram257_run0.bind (run row36647Orientation.signs 8 0x80528542504250418240821085a982a94296408598549254815480549562408140518041502185a981a9429698549254915421549562954292a1a96185a9429698549254915495626152854292a1a96182a94296619492549154215495626152954292a1a961425121a9)) = box36647_4_gram257_run8 := by decide +kernel

private def box36647_4_gram257_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram257_run8.bind (run row36647Orientation.signs 8 0x80528542504250418240821085a982a94296408598549254815480549562408140518041502185a981a9429698549254915421549562954292a1a96185a9429698549254915495626152854292a1a96182a94296619492549154))).map Grid.toRows)
private def box36647_4_gram257_run16 : Option (Grid 11) := box36647_4_gram257_run16Rows.map Grid.ofRows
private theorem box36647_4_gram257_run16_eq : (box36647_4_gram257_run8.bind (run row36647Orientation.signs 8 0x80528542504250418240821085a982a94296408598549254815480549562408140518041502185a981a9429698549254915421549562954292a1a96185a9429698549254915495626152854292a1a96182a94296619492549154)) = box36647_4_gram257_run16 := by decide +kernel

private def box36647_4_gram257_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram257_run16.bind (run row36647Orientation.signs 8 0x80528542504250418240821085a982a94296408598549254815480549562408140518041502185a981a9429698549254915421549562954292a1a96185a9429698549254915495626152))).map Grid.toRows)
private def box36647_4_gram257_run24 : Option (Grid 11) := box36647_4_gram257_run24Rows.map Grid.ofRows
private theorem box36647_4_gram257_run24_eq : (box36647_4_gram257_run16.bind (run row36647Orientation.signs 8 0x80528542504250418240821085a982a94296408598549254815480549562408140518041502185a981a9429698549254915421549562954292a1a96185a9429698549254915495626152)) = box36647_4_gram257_run24 := by decide +kernel

private def box36647_4_gram257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram257_run24.bind (run row36647Orientation.signs 8 0x80528542504250418240821085a982a94296408598549254815480549562408140518041502185a981a9429698549254915421549562954292a1))).map Grid.toRows)
private def box36647_4_gram257_run32 : Option (Grid 11) := box36647_4_gram257_run32Rows.map Grid.ofRows
private theorem box36647_4_gram257_run32_eq : (box36647_4_gram257_run24.bind (run row36647Orientation.signs 8 0x80528542504250418240821085a982a94296408598549254815480549562408140518041502185a981a9429698549254915421549562954292a1)) = box36647_4_gram257_run32 := by decide +kernel

private def box36647_4_gram257_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram257_run32.bind (run row36647Orientation.signs 8 0x80528542504250418240821085a982a94296408598549254815480549562408140518041502185a981a9))).map Grid.toRows)
private def box36647_4_gram257_run40 : Option (Grid 11) := box36647_4_gram257_run40Rows.map Grid.ofRows
private theorem box36647_4_gram257_run40_eq : (box36647_4_gram257_run32.bind (run row36647Orientation.signs 8 0x80528542504250418240821085a982a94296408598549254815480549562408140518041502185a981a9)) = box36647_4_gram257_run40 := by decide +kernel

private def box36647_4_gram257_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram257_run40.bind (run row36647Orientation.signs 8 0x80528542504250418240821085a982a942964085985492548154))).map Grid.toRows)
private def box36647_4_gram257_run48 : Option (Grid 11) := box36647_4_gram257_run48Rows.map Grid.ofRows
private theorem box36647_4_gram257_run48_eq : (box36647_4_gram257_run40.bind (run row36647Orientation.signs 8 0x80528542504250418240821085a982a942964085985492548154)) = box36647_4_gram257_run48 := by decide +kernel

private def box36647_4_gram257_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram257_run48.bind (run row36647Orientation.signs 5 0x80528542504250418240))).map Grid.toRows)
private def box36647_4_gram257_run56 : Option (Grid 11) := box36647_4_gram257_run56Rows.map Grid.ofRows
private theorem box36647_4_gram257_run56_eq : (box36647_4_gram257_run48.bind (run row36647Orientation.signs 5 0x80528542504250418240)) = box36647_4_gram257_run56 := by decide +kernel

private theorem box36647_4_gram257_run : box36647_4_gram256_left.bind (run row36647Orientation.signs 61 0x80528542504250418240821085a982a94296408598549254815480549562408140518041502185a981a9429698549254915421549562954292a1a96185a9429698549254915495626152854292a1a96182a94296619492549154215495626152954292a1a961425121a942966194915492a1a961619495649154) = box36647_4_gram257_run56 :=
  run_from_eq row36647Orientation.signs 8 53 0x80528542504250418240821085a982a94296408598549254815480549562408140518041502185a981a9429698549254915421549562954292a1a96185a9429698549254915495626152854292a1a96182a94296619492549154215495626152954292a1a961425121a942966194915492a1a961619495649154 box36647_4_gram257_run0_eq (run_from_eq row36647Orientation.signs 8 45 0x80528542504250418240821085a982a94296408598549254815480549562408140518041502185a981a9429698549254915421549562954292a1a96185a9429698549254915495626152854292a1a96182a94296619492549154215495626152954292a1a961425121a9 box36647_4_gram257_run8_eq (run_from_eq row36647Orientation.signs 8 37 0x80528542504250418240821085a982a94296408598549254815480549562408140518041502185a981a9429698549254915421549562954292a1a96185a9429698549254915495626152854292a1a96182a94296619492549154 box36647_4_gram257_run16_eq (run_from_eq row36647Orientation.signs 8 29 0x80528542504250418240821085a982a94296408598549254815480549562408140518041502185a981a9429698549254915421549562954292a1a96185a9429698549254915495626152 box36647_4_gram257_run24_eq (run_from_eq row36647Orientation.signs 8 21 0x80528542504250418240821085a982a94296408598549254815480549562408140518041502185a981a9429698549254915421549562954292a1 box36647_4_gram257_run32_eq (run_from_eq row36647Orientation.signs 8 13 0x80528542504250418240821085a982a94296408598549254815480549562408140518041502185a981a9 box36647_4_gram257_run40_eq (run_from_eq row36647Orientation.signs 8 5 0x80528542504250418240821085a982a942964085985492548154 box36647_4_gram257_run48_eq (box36647_4_gram257_run56_eq)))))))

def box36647_4_gram257 : Tree 11 := .close 61 0x80528542504250418240821085a982a94296408598549254815480549562408140518041502185a981a9429698549254915421549562954292a1a96185a9429698549254915495626152854292a1a96182a94296619492549154215495626152954292a1a961425121a942966194915492a1a961619495649154
private theorem box36647_4_gram257_checked : box36647_4_gram257.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram256_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram257_run (by decide +kernel)

private def box36647_4_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram256_right.bind (run row36647Orientation.signs 8 0x7043438270824082437287428042704270324081405150218210321082a981a97495a19531849854725491548154215480549562954292a14081a9614051804150213120321085a981a94296749561949854925491542154956261529542854292a1a9614251312082a94296619492549154215495626152a942954292a1a961425121a9429674656194a96492549154a4524251))).map Grid.toRows)
private def box36647_4_gram258_run0 : Option (Grid 11) := box36647_4_gram258_run0Rows.map Grid.ofRows
private theorem box36647_4_gram258_run0_eq : (box36647_4_gram256_right.bind (run row36647Orientation.signs 8 0x7043438270824082437287428042704270324081405150218210321082a981a97495a19531849854725491548154215480549562954292a14081a9614051804150213120321085a981a94296749561949854925491542154956261529542854292a1a9614251312082a94296619492549154215495626152a942954292a1a961425121a9429674656194a96492549154a4524251)) = box36647_4_gram258_run0 := by decide +kernel

private def box36647_4_gram258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram258_run0.bind (run row36647Orientation.signs 8 0x7043438270824082437287428042704270324081405150218210321082a981a97495a19531849854725491548154215480549562954292a14081a9614051804150213120321085a981a94296749561949854925491542154956261529542854292a1a9614251312082a94296619492549154215495626152a942954292a1a961425121a9))).map Grid.toRows)
private def box36647_4_gram258_run8 : Option (Grid 11) := box36647_4_gram258_run8Rows.map Grid.ofRows
private theorem box36647_4_gram258_run8_eq : (box36647_4_gram258_run0.bind (run row36647Orientation.signs 8 0x7043438270824082437287428042704270324081405150218210321082a981a97495a19531849854725491548154215480549562954292a14081a9614051804150213120321085a981a94296749561949854925491542154956261529542854292a1a9614251312082a94296619492549154215495626152a942954292a1a961425121a9)) = box36647_4_gram258_run8 := by decide +kernel

private def box36647_4_gram258_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram258_run8.bind (run row36647Orientation.signs 8 0x7043438270824082437287428042704270324081405150218210321082a981a97495a19531849854725491548154215480549562954292a14081a9614051804150213120321085a981a94296749561949854925491542154956261529542854292a1a9614251312082a942966194925491542154))).map Grid.toRows)
private def box36647_4_gram258_run16 : Option (Grid 11) := box36647_4_gram258_run16Rows.map Grid.ofRows
private theorem box36647_4_gram258_run16_eq : (box36647_4_gram258_run8.bind (run row36647Orientation.signs 8 0x7043438270824082437287428042704270324081405150218210321082a981a97495a19531849854725491548154215480549562954292a14081a9614051804150213120321085a981a94296749561949854925491542154956261529542854292a1a9614251312082a942966194925491542154)) = box36647_4_gram258_run16 := by decide +kernel

private def box36647_4_gram258_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram258_run16.bind (run row36647Orientation.signs 8 0x7043438270824082437287428042704270324081405150218210321082a981a97495a19531849854725491548154215480549562954292a14081a9614051804150213120321085a981a94296749561949854925491542154956261529542854292a1a961))).map Grid.toRows)
private def box36647_4_gram258_run24 : Option (Grid 11) := box36647_4_gram258_run24Rows.map Grid.ofRows
private theorem box36647_4_gram258_run24_eq : (box36647_4_gram258_run16.bind (run row36647Orientation.signs 8 0x7043438270824082437287428042704270324081405150218210321082a981a97495a19531849854725491548154215480549562954292a14081a9614051804150213120321085a981a94296749561949854925491542154956261529542854292a1a961)) = box36647_4_gram258_run24 := by decide +kernel

private def box36647_4_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram258_run24.bind (run row36647Orientation.signs 8 0x7043438270824082437287428042704270324081405150218210321082a981a97495a19531849854725491548154215480549562954292a14081a9614051804150213120321085a981a942967495619498549254))).map Grid.toRows)
private def box36647_4_gram258_run32 : Option (Grid 11) := box36647_4_gram258_run32Rows.map Grid.ofRows
private theorem box36647_4_gram258_run32_eq : (box36647_4_gram258_run24.bind (run row36647Orientation.signs 8 0x7043438270824082437287428042704270324081405150218210321082a981a97495a19531849854725491548154215480549562954292a14081a9614051804150213120321085a981a942967495619498549254)) = box36647_4_gram258_run32 := by decide +kernel

private def box36647_4_gram258_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram258_run32.bind (run row36647Orientation.signs 8 0x7043438270824082437287428042704270324081405150218210321082a981a97495a19531849854725491548154215480549562954292a14081a9614051804150213120))).map Grid.toRows)
private def box36647_4_gram258_run40 : Option (Grid 11) := box36647_4_gram258_run40Rows.map Grid.ofRows
private theorem box36647_4_gram258_run40_eq : (box36647_4_gram258_run32.bind (run row36647Orientation.signs 8 0x7043438270824082437287428042704270324081405150218210321082a981a97495a19531849854725491548154215480549562954292a14081a9614051804150213120)) = box36647_4_gram258_run40 := by decide +kernel

private def box36647_4_gram258_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram258_run40.bind (run row36647Orientation.signs 8 0x7043438270824082437287428042704270324081405150218210321082a981a97495a19531849854725491548154215480549562))).map Grid.toRows)
private def box36647_4_gram258_run48 : Option (Grid 11) := box36647_4_gram258_run48Rows.map Grid.ofRows
private theorem box36647_4_gram258_run48_eq : (box36647_4_gram258_run40.bind (run row36647Orientation.signs 8 0x7043438270824082437287428042704270324081405150218210321082a981a97495a19531849854725491548154215480549562)) = box36647_4_gram258_run48 := by decide +kernel

private def box36647_4_gram258_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram258_run48.bind (run row36647Orientation.signs 8 0x7043438270824082437287428042704270324081405150218210321082a981a97495a195))).map Grid.toRows)
private def box36647_4_gram258_run56 : Option (Grid 11) := box36647_4_gram258_run56Rows.map Grid.ofRows
private theorem box36647_4_gram258_run56_eq : (box36647_4_gram258_run48.bind (run row36647Orientation.signs 8 0x7043438270824082437287428042704270324081405150218210321082a981a97495a195)) = box36647_4_gram258_run56 := by decide +kernel

private def box36647_4_gram258_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram258_run56.bind (run row36647Orientation.signs 8 0x7043438270824082437287428042704270324081))).map Grid.toRows)
private def box36647_4_gram258_run64 : Option (Grid 11) := box36647_4_gram258_run64Rows.map Grid.ofRows
private theorem box36647_4_gram258_run64_eq : (box36647_4_gram258_run56.bind (run row36647Orientation.signs 8 0x7043438270824082437287428042704270324081)) = box36647_4_gram258_run64 := by decide +kernel

private def box36647_4_gram258_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram258_run64.bind (run row36647Orientation.signs 2 0x70434382))).map Grid.toRows)
private def box36647_4_gram258_run72 : Option (Grid 11) := box36647_4_gram258_run72Rows.map Grid.ofRows
private theorem box36647_4_gram258_run72_eq : (box36647_4_gram258_run64.bind (run row36647Orientation.signs 2 0x70434382)) = box36647_4_gram258_run72 := by decide +kernel

private theorem box36647_4_gram258_run : box36647_4_gram256_right.bind (run row36647Orientation.signs 74 0x7043438270824082437287428042704270324081405150218210321082a981a97495a19531849854725491548154215480549562954292a14081a9614051804150213120321085a981a94296749561949854925491542154956261529542854292a1a9614251312082a94296619492549154215495626152a942954292a1a961425121a9429674656194a96492549154a4524251) = box36647_4_gram258_run72 :=
  run_from_eq row36647Orientation.signs 8 66 0x7043438270824082437287428042704270324081405150218210321082a981a97495a19531849854725491548154215480549562954292a14081a9614051804150213120321085a981a94296749561949854925491542154956261529542854292a1a9614251312082a94296619492549154215495626152a942954292a1a961425121a9429674656194a96492549154a4524251 box36647_4_gram258_run0_eq (run_from_eq row36647Orientation.signs 8 58 0x7043438270824082437287428042704270324081405150218210321082a981a97495a19531849854725491548154215480549562954292a14081a9614051804150213120321085a981a94296749561949854925491542154956261529542854292a1a9614251312082a94296619492549154215495626152a942954292a1a961425121a9 box36647_4_gram258_run8_eq (run_from_eq row36647Orientation.signs 8 50 0x7043438270824082437287428042704270324081405150218210321082a981a97495a19531849854725491548154215480549562954292a14081a9614051804150213120321085a981a94296749561949854925491542154956261529542854292a1a9614251312082a942966194925491542154 box36647_4_gram258_run16_eq (run_from_eq row36647Orientation.signs 8 42 0x7043438270824082437287428042704270324081405150218210321082a981a97495a19531849854725491548154215480549562954292a14081a9614051804150213120321085a981a94296749561949854925491542154956261529542854292a1a961 box36647_4_gram258_run24_eq (run_from_eq row36647Orientation.signs 8 34 0x7043438270824082437287428042704270324081405150218210321082a981a97495a19531849854725491548154215480549562954292a14081a9614051804150213120321085a981a942967495619498549254 box36647_4_gram258_run32_eq (run_from_eq row36647Orientation.signs 8 26 0x7043438270824082437287428042704270324081405150218210321082a981a97495a19531849854725491548154215480549562954292a14081a9614051804150213120 box36647_4_gram258_run40_eq (run_from_eq row36647Orientation.signs 8 18 0x7043438270824082437287428042704270324081405150218210321082a981a97495a19531849854725491548154215480549562 box36647_4_gram258_run48_eq (run_from_eq row36647Orientation.signs 8 10 0x7043438270824082437287428042704270324081405150218210321082a981a97495a195 box36647_4_gram258_run56_eq (run_from_eq row36647Orientation.signs 8 2 0x7043438270824082437287428042704270324081 box36647_4_gram258_run64_eq (box36647_4_gram258_run72_eq)))))))))

def box36647_4_gram258 : Tree 11 := .close 74 0x7043438270824082437287428042704270324081405150218210321082a981a97495a19531849854725491548154215480549562954292a14081a9614051804150213120321085a981a94296749561949854925491542154956261529542854292a1a9614251312082a94296619492549154215495626152a942954292a1a961425121a9429674656194a96492549154a4524251
private theorem box36647_4_gram258_checked : box36647_4_gram258.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram256_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram258_run (by decide +kernel)

def box36647_4_gram256 : Tree 11 := .split 9 0x429692a1a9649864915482a6a49686949564 4 5 (55391853107820) box36647_4_gram257 box36647_4_gram258
private theorem box36647_4_gram256_checked : box36647_4_gram256.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram255_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram256_run box36647_4_gram256_left_eq box36647_4_gram256_right_eq box36647_4_gram257_checked box36647_4_gram258_checked

private def box36647_4_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram255_right.bind (run row36647Orientation.signs 8 0x4296925442969254429692544296925442969254429692a19154a9649564))).map Grid.toRows)
private def box36647_4_gram259_run0 : Option (Grid 11) := box36647_4_gram259_run0Rows.map Grid.ofRows
private theorem box36647_4_gram259_run0_eq : (box36647_4_gram255_right.bind (run row36647Orientation.signs 8 0x4296925442969254429692544296925442969254429692a19154a9649564)) = box36647_4_gram259_run0 := by decide +kernel

private def box36647_4_gram259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram259_run0.bind (run row36647Orientation.signs 7 0x4296925442969254429692544296))).map Grid.toRows)
private def box36647_4_gram259_run8 : Option (Grid 11) := box36647_4_gram259_run8Rows.map Grid.ofRows
private theorem box36647_4_gram259_run8_eq : (box36647_4_gram259_run0.bind (run row36647Orientation.signs 7 0x4296925442969254429692544296)) = box36647_4_gram259_run8 := by decide +kernel

private theorem box36647_4_gram259_run : box36647_4_gram255_right.bind (run row36647Orientation.signs 15 0x4296925442969254429692544296925442969254429692a19154a9649564) = box36647_4_gram259_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x4296925442969254429692544296925442969254429692a19154a9649564 box36647_4_gram259_run0_eq (box36647_4_gram259_run8_eq)

private def box36647_4_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram259_run8 0 0 4 5 (55391853107820) false).map Grid.toRows)
private def box36647_4_gram259_left : Option (Grid 11) := box36647_4_gram259_leftRows.map Grid.ofRows
private theorem box36647_4_gram259_left_eq : splitChild? row36647Orientation.signs box36647_4_gram259_run8 0 0 4 5 (55391853107820) false = box36647_4_gram259_left := by decide +kernel

private def box36647_4_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram259_run8 0 0 4 5 (55391853107820) true).map Grid.toRows)
private def box36647_4_gram259_right : Option (Grid 11) := box36647_4_gram259_rightRows.map Grid.ofRows
private theorem box36647_4_gram259_right_eq : splitChild? row36647Orientation.signs box36647_4_gram259_run8 0 0 4 5 (55391853107820) true = box36647_4_gram259_right := by decide +kernel

private def box36647_4_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram259_left.bind (run row36647Orientation.signs 8 0x526464526542425121a642656194915495424251))).map Grid.toRows)
private def box36647_4_gram260_run0 : Option (Grid 11) := box36647_4_gram260_run0Rows.map Grid.ofRows
private theorem box36647_4_gram260_run0_eq : (box36647_4_gram259_left.bind (run row36647Orientation.signs 8 0x526464526542425121a642656194915495424251)) = box36647_4_gram260_run0 := by decide +kernel

private def box36647_4_gram260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram260_run0.bind (run row36647Orientation.signs 2 0x52646452))).map Grid.toRows)
private def box36647_4_gram260_run8 : Option (Grid 11) := box36647_4_gram260_run8Rows.map Grid.ofRows
private theorem box36647_4_gram260_run8_eq : (box36647_4_gram260_run0.bind (run row36647Orientation.signs 2 0x52646452)) = box36647_4_gram260_run8 := by decide +kernel

private theorem box36647_4_gram260_run : box36647_4_gram259_left.bind (run row36647Orientation.signs 10 0x526464526542425121a642656194915495424251) = box36647_4_gram260_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x526464526542425121a642656194915495424251 box36647_4_gram260_run0_eq (box36647_4_gram260_run8_eq)

def box36647_4_gram260 : Tree 11 := .close 10 0x526464526542425121a642656194915495424251
private theorem box36647_4_gram260_checked : box36647_4_gram260.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram259_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram260_run (by decide +kernel)

private def box36647_4_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram259_right.bind (run row36647Orientation.signs 8 0x429692649254425121a94296a964956492549154a4524251))).map Grid.toRows)
private def box36647_4_gram261_run0 : Option (Grid 11) := box36647_4_gram261_run0Rows.map Grid.ofRows
private theorem box36647_4_gram261_run0_eq : (box36647_4_gram259_right.bind (run row36647Orientation.signs 8 0x429692649254425121a94296a964956492549154a4524251)) = box36647_4_gram261_run0 := by decide +kernel

private def box36647_4_gram261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram261_run0.bind (run row36647Orientation.signs 4 0x4296926492544251))).map Grid.toRows)
private def box36647_4_gram261_run8 : Option (Grid 11) := box36647_4_gram261_run8Rows.map Grid.ofRows
private theorem box36647_4_gram261_run8_eq : (box36647_4_gram261_run0.bind (run row36647Orientation.signs 4 0x4296926492544251)) = box36647_4_gram261_run8 := by decide +kernel

private theorem box36647_4_gram261_run : box36647_4_gram259_right.bind (run row36647Orientation.signs 12 0x429692649254425121a94296a964956492549154a4524251) = box36647_4_gram261_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x429692649254425121a94296a964956492549154a4524251 box36647_4_gram261_run0_eq (box36647_4_gram261_run8_eq)

def box36647_4_gram261 : Tree 11 := .close 12 0x429692649254425121a94296a964956492549154a4524251
private theorem box36647_4_gram261_checked : box36647_4_gram261.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram259_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram261_run (by decide +kernel)

def box36647_4_gram259 : Tree 11 := .split 15 0x4296925442969254429692544296925442969254429692a19154a9649564 4 5 (55391853107820) box36647_4_gram260 box36647_4_gram261
private theorem box36647_4_gram259_checked : box36647_4_gram259.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram255_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram259_run box36647_4_gram259_left_eq box36647_4_gram259_right_eq box36647_4_gram260_checked box36647_4_gram261_checked

def box36647_4_gram255 : Tree 11 := .split 4 0x6152425121a5a265 4 6 (-170735203596236) box36647_4_gram256 box36647_4_gram259
private theorem box36647_4_gram255_checked : box36647_4_gram255.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram254_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram255_run box36647_4_gram255_left_eq box36647_4_gram255_right_eq box36647_4_gram256_checked box36647_4_gram259_checked

private def box36647_4_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram254_right.bind (run row36647Orientation.signs 8 0x927676a59154a7526152425195a621a5a265))).map Grid.toRows)
private def box36647_4_gram262_run0 : Option (Grid 11) := box36647_4_gram262_run0Rows.map Grid.ofRows
private theorem box36647_4_gram262_run0_eq : (box36647_4_gram254_right.bind (run row36647Orientation.signs 8 0x927676a59154a7526152425195a621a5a265)) = box36647_4_gram262_run0 := by decide +kernel

private def box36647_4_gram262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram262_run0.bind (run row36647Orientation.signs 1 0x9276))).map Grid.toRows)
private def box36647_4_gram262_run8 : Option (Grid 11) := box36647_4_gram262_run8Rows.map Grid.ofRows
private theorem box36647_4_gram262_run8_eq : (box36647_4_gram262_run0.bind (run row36647Orientation.signs 1 0x9276)) = box36647_4_gram262_run8 := by decide +kernel

private theorem box36647_4_gram262_run : box36647_4_gram254_right.bind (run row36647Orientation.signs 9 0x927676a59154a7526152425195a621a5a265) = box36647_4_gram262_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x927676a59154a7526152425195a621a5a265 box36647_4_gram262_run0_eq (box36647_4_gram262_run8_eq)

private def box36647_4_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram262_run8 0 0 4 6 (-170735203596236) false).map Grid.toRows)
private def box36647_4_gram262_left : Option (Grid 11) := box36647_4_gram262_leftRows.map Grid.ofRows
private theorem box36647_4_gram262_left_eq : splitChild? row36647Orientation.signs box36647_4_gram262_run8 0 0 4 6 (-170735203596236) false = box36647_4_gram262_left := by decide +kernel

private def box36647_4_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram262_run8 0 0 4 6 (-170735203596236) true).map Grid.toRows)
private def box36647_4_gram262_right : Option (Grid 11) := box36647_4_gram262_rightRows.map Grid.ofRows
private theorem box36647_4_gram262_right_eq : splitChild? row36647Orientation.signs box36647_4_gram262_run8 0 0 4 6 (-170735203596236) true = box36647_4_gram262_right := by decide +kernel

private def box36647_4_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram262_left.bind (run row36647Orientation.signs 8 0xa120a210a195a265659491542154a08391a295629542a34292a1a9618041a021321081a943a84296a26565949854925491542154a4929562a4526152a0529542a34292a1a961312085a985a64296617591547154215443729562a452615292a1a961425121a9749642969276617576949274a96491547154a45292a14297a4967496a9867465986495648654))).map Grid.toRows)
private def box36647_4_gram263_run0 : Option (Grid 11) := box36647_4_gram263_run0Rows.map Grid.ofRows
private theorem box36647_4_gram263_run0_eq : (box36647_4_gram262_left.bind (run row36647Orientation.signs 8 0xa120a210a195a265659491542154a08391a295629542a34292a1a9618041a021321081a943a84296a26565949854925491542154a4929562a4526152a0529542a34292a1a961312085a985a64296617591547154215443729562a452615292a1a961425121a9749642969276617576949274a96491547154a45292a14297a4967496a9867465986495648654)) = box36647_4_gram263_run0 := by decide +kernel

private def box36647_4_gram263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram263_run0.bind (run row36647Orientation.signs 8 0xa120a210a195a265659491542154a08391a295629542a34292a1a9618041a021321081a943a84296a26565949854925491542154a4929562a4526152a0529542a34292a1a961312085a985a64296617591547154215443729562a452615292a1a961425121a9749642969276617576949274a96491547154a45292a1))).map Grid.toRows)
private def box36647_4_gram263_run8 : Option (Grid 11) := box36647_4_gram263_run8Rows.map Grid.ofRows
private theorem box36647_4_gram263_run8_eq : (box36647_4_gram263_run0.bind (run row36647Orientation.signs 8 0xa120a210a195a265659491542154a08391a295629542a34292a1a9618041a021321081a943a84296a26565949854925491542154a4929562a4526152a0529542a34292a1a961312085a985a64296617591547154215443729562a452615292a1a961425121a9749642969276617576949274a96491547154a45292a1)) = box36647_4_gram263_run8 := by decide +kernel

private def box36647_4_gram263_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram263_run8.bind (run row36647Orientation.signs 8 0xa120a210a195a265659491542154a08391a295629542a34292a1a9618041a021321081a943a84296a26565949854925491542154a4929562a4526152a0529542a34292a1a961312085a985a64296617591547154215443729562a452615292a1a961425121a9749642969276))).map Grid.toRows)
private def box36647_4_gram263_run16 : Option (Grid 11) := box36647_4_gram263_run16Rows.map Grid.ofRows
private theorem box36647_4_gram263_run16_eq : (box36647_4_gram263_run8.bind (run row36647Orientation.signs 8 0xa120a210a195a265659491542154a08391a295629542a34292a1a9618041a021321081a943a84296a26565949854925491542154a4929562a4526152a0529542a34292a1a961312085a985a64296617591547154215443729562a452615292a1a961425121a9749642969276)) = box36647_4_gram263_run16 := by decide +kernel

private def box36647_4_gram263_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram263_run16.bind (run row36647Orientation.signs 8 0xa120a210a195a265659491542154a08391a295629542a34292a1a9618041a021321081a943a84296a26565949854925491542154a4929562a4526152a0529542a34292a1a961312085a985a64296617591547154215443729562a452))).map Grid.toRows)
private def box36647_4_gram263_run24 : Option (Grid 11) := box36647_4_gram263_run24Rows.map Grid.ofRows
private theorem box36647_4_gram263_run24_eq : (box36647_4_gram263_run16.bind (run row36647Orientation.signs 8 0xa120a210a195a265659491542154a08391a295629542a34292a1a9618041a021321081a943a84296a26565949854925491542154a4929562a4526152a0529542a34292a1a961312085a985a64296617591547154215443729562a452)) = box36647_4_gram263_run24 := by decide +kernel

private def box36647_4_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram263_run24.bind (run row36647Orientation.signs 8 0xa120a210a195a265659491542154a08391a295629542a34292a1a9618041a021321081a943a84296a26565949854925491542154a4929562a4526152a0529542a34292a1a961312085a985a6))).map Grid.toRows)
private def box36647_4_gram263_run32 : Option (Grid 11) := box36647_4_gram263_run32Rows.map Grid.ofRows
private theorem box36647_4_gram263_run32_eq : (box36647_4_gram263_run24.bind (run row36647Orientation.signs 8 0xa120a210a195a265659491542154a08391a295629542a34292a1a9618041a021321081a943a84296a26565949854925491542154a4929562a4526152a0529542a34292a1a961312085a985a6)) = box36647_4_gram263_run32 := by decide +kernel

private def box36647_4_gram263_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram263_run32.bind (run row36647Orientation.signs 8 0xa120a210a195a265659491542154a08391a295629542a34292a1a9618041a021321081a943a84296a26565949854925491542154a4929562a4526152))).map Grid.toRows)
private def box36647_4_gram263_run40 : Option (Grid 11) := box36647_4_gram263_run40Rows.map Grid.ofRows
private theorem box36647_4_gram263_run40_eq : (box36647_4_gram263_run32.bind (run row36647Orientation.signs 8 0xa120a210a195a265659491542154a08391a295629542a34292a1a9618041a021321081a943a84296a26565949854925491542154a4929562a4526152)) = box36647_4_gram263_run40 := by decide +kernel

private def box36647_4_gram263_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram263_run40.bind (run row36647Orientation.signs 8 0xa120a210a195a265659491542154a08391a295629542a34292a1a9618041a021321081a943a84296a2656594))).map Grid.toRows)
private def box36647_4_gram263_run48 : Option (Grid 11) := box36647_4_gram263_run48Rows.map Grid.ofRows
private theorem box36647_4_gram263_run48_eq : (box36647_4_gram263_run40.bind (run row36647Orientation.signs 8 0xa120a210a195a265659491542154a08391a295629542a34292a1a9618041a021321081a943a84296a2656594)) = box36647_4_gram263_run48 := by decide +kernel

private def box36647_4_gram263_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram263_run48.bind (run row36647Orientation.signs 8 0xa120a210a195a265659491542154a08391a295629542a34292a1a961))).map Grid.toRows)
private def box36647_4_gram263_run56 : Option (Grid 11) := box36647_4_gram263_run56Rows.map Grid.ofRows
private theorem box36647_4_gram263_run56_eq : (box36647_4_gram263_run48.bind (run row36647Orientation.signs 8 0xa120a210a195a265659491542154a08391a295629542a34292a1a961)) = box36647_4_gram263_run56 := by decide +kernel

private def box36647_4_gram263_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram263_run56.bind (run row36647Orientation.signs 6 0xa120a210a195a26565949154))).map Grid.toRows)
private def box36647_4_gram263_run64 : Option (Grid 11) := box36647_4_gram263_run64Rows.map Grid.ofRows
private theorem box36647_4_gram263_run64_eq : (box36647_4_gram263_run56.bind (run row36647Orientation.signs 6 0xa120a210a195a26565949154)) = box36647_4_gram263_run64 := by decide +kernel

private theorem box36647_4_gram263_run : box36647_4_gram262_left.bind (run row36647Orientation.signs 70 0xa120a210a195a265659491542154a08391a295629542a34292a1a9618041a021321081a943a84296a26565949854925491542154a4929562a4526152a0529542a34292a1a961312085a985a64296617591547154215443729562a452615292a1a961425121a9749642969276617576949274a96491547154a45292a14297a4967496a9867465986495648654) = box36647_4_gram263_run64 :=
  run_from_eq row36647Orientation.signs 8 62 0xa120a210a195a265659491542154a08391a295629542a34292a1a9618041a021321081a943a84296a26565949854925491542154a4929562a4526152a0529542a34292a1a961312085a985a64296617591547154215443729562a452615292a1a961425121a9749642969276617576949274a96491547154a45292a14297a4967496a9867465986495648654 box36647_4_gram263_run0_eq (run_from_eq row36647Orientation.signs 8 54 0xa120a210a195a265659491542154a08391a295629542a34292a1a9618041a021321081a943a84296a26565949854925491542154a4929562a4526152a0529542a34292a1a961312085a985a64296617591547154215443729562a452615292a1a961425121a9749642969276617576949274a96491547154a45292a1 box36647_4_gram263_run8_eq (run_from_eq row36647Orientation.signs 8 46 0xa120a210a195a265659491542154a08391a295629542a34292a1a9618041a021321081a943a84296a26565949854925491542154a4929562a4526152a0529542a34292a1a961312085a985a64296617591547154215443729562a452615292a1a961425121a9749642969276 box36647_4_gram263_run16_eq (run_from_eq row36647Orientation.signs 8 38 0xa120a210a195a265659491542154a08391a295629542a34292a1a9618041a021321081a943a84296a26565949854925491542154a4929562a4526152a0529542a34292a1a961312085a985a64296617591547154215443729562a452 box36647_4_gram263_run24_eq (run_from_eq row36647Orientation.signs 8 30 0xa120a210a195a265659491542154a08391a295629542a34292a1a9618041a021321081a943a84296a26565949854925491542154a4929562a4526152a0529542a34292a1a961312085a985a6 box36647_4_gram263_run32_eq (run_from_eq row36647Orientation.signs 8 22 0xa120a210a195a265659491542154a08391a295629542a34292a1a9618041a021321081a943a84296a26565949854925491542154a4929562a4526152 box36647_4_gram263_run40_eq (run_from_eq row36647Orientation.signs 8 14 0xa120a210a195a265659491542154a08391a295629542a34292a1a9618041a021321081a943a84296a2656594 box36647_4_gram263_run48_eq (run_from_eq row36647Orientation.signs 8 6 0xa120a210a195a265659491542154a08391a295629542a34292a1a961 box36647_4_gram263_run56_eq (box36647_4_gram263_run64_eq))))))))

def box36647_4_gram263 : Tree 11 := .close 70 0xa120a210a195a265659491542154a08391a295629542a34292a1a9618041a021321081a943a84296a26565949854925491542154a4929562a4526152a0529542a34292a1a961312085a985a64296617591547154215443729562a452615292a1a961425121a9749642969276617576949274a96491547154a45292a14297a4967496a9867465986495648654
private theorem box36647_4_gram263_checked : box36647_4_gram263.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram262_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram263_run (by decide +kernel)

private def box36647_4_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram262_right.bind (run row36647Orientation.signs 8 0x42969264425121a9429692a1a9616194a96491549564))).map Grid.toRows)
private def box36647_4_gram264_run0 : Option (Grid 11) := box36647_4_gram264_run0Rows.map Grid.ofRows
private theorem box36647_4_gram264_run0_eq : (box36647_4_gram262_right.bind (run row36647Orientation.signs 8 0x42969264425121a9429692a1a9616194a96491549564)) = box36647_4_gram264_run0 := by decide +kernel

private def box36647_4_gram264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram264_run0.bind (run row36647Orientation.signs 3 0x429692644251))).map Grid.toRows)
private def box36647_4_gram264_run8 : Option (Grid 11) := box36647_4_gram264_run8Rows.map Grid.ofRows
private theorem box36647_4_gram264_run8_eq : (box36647_4_gram264_run0.bind (run row36647Orientation.signs 3 0x429692644251)) = box36647_4_gram264_run8 := by decide +kernel

private theorem box36647_4_gram264_run : box36647_4_gram262_right.bind (run row36647Orientation.signs 11 0x42969264425121a9429692a1a9616194a96491549564) = box36647_4_gram264_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x42969264425121a9429692a1a9616194a96491549564 box36647_4_gram264_run0_eq (box36647_4_gram264_run8_eq)

def box36647_4_gram264 : Tree 11 := .close 11 0x42969264425121a9429692a1a9616194a96491549564
private theorem box36647_4_gram264_checked : box36647_4_gram264.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram262_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram264_run (by decide +kernel)

def box36647_4_gram262 : Tree 11 := .split 9 0x927676a59154a7526152425195a621a5a265 4 6 (-170735203596236) box36647_4_gram263 box36647_4_gram264
private theorem box36647_4_gram262_checked : box36647_4_gram262.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram254_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram262_run box36647_4_gram262_left_eq box36647_4_gram262_right_eq box36647_4_gram263_checked box36647_4_gram264_checked

def box36647_4_gram254 : Tree 11 := .split 1 0x4051 5 6 (170735203596235) box36647_4_gram255 box36647_4_gram262
private theorem box36647_4_gram254_checked : box36647_4_gram254.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram253_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram254_run box36647_4_gram254_left_eq box36647_4_gram254_right_eq box36647_4_gram255_checked box36647_4_gram262_checked

private theorem box36647_4_gram265_run : box36647_4_gram253_right.bind (run row36647Orientation.signs 0 0x0) = box36647_4_gram253_right :=
  run_from_zero row36647Orientation.signs 0 box36647_4_gram253_right

private def box36647_4_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram253_right 0 0 5 6 (170735203596235) false).map Grid.toRows)
private def box36647_4_gram265_left : Option (Grid 11) := box36647_4_gram265_leftRows.map Grid.ofRows
private theorem box36647_4_gram265_left_eq : splitChild? row36647Orientation.signs box36647_4_gram253_right 0 0 5 6 (170735203596235) false = box36647_4_gram265_left := by decide +kernel

private def box36647_4_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram253_right 0 0 5 6 (170735203596235) true).map Grid.toRows)
private def box36647_4_gram265_right : Option (Grid 11) := box36647_4_gram265_rightRows.map Grid.ofRows
private theorem box36647_4_gram265_right_eq : splitChild? row36647Orientation.signs box36647_4_gram253_right 0 0 5 6 (170735203596235) true = box36647_4_gram265_right := by decide +kernel

private def box36647_4_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram265_left.bind (run row36647Orientation.signs 3 0x615221a5a265))).map Grid.toRows)
private def box36647_4_gram266_run0 : Option (Grid 11) := box36647_4_gram266_run0Rows.map Grid.ofRows
private theorem box36647_4_gram266_run0_eq : (box36647_4_gram265_left.bind (run row36647Orientation.signs 3 0x615221a5a265)) = box36647_4_gram266_run0 := by decide +kernel

private theorem box36647_4_gram266_run : box36647_4_gram265_left.bind (run row36647Orientation.signs 3 0x615221a5a265) = box36647_4_gram266_run0 :=
  box36647_4_gram266_run0_eq

private def box36647_4_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram266_run0 0 0 4 6 (-170735203596236) false).map Grid.toRows)
private def box36647_4_gram266_left : Option (Grid 11) := box36647_4_gram266_leftRows.map Grid.ofRows
private theorem box36647_4_gram266_left_eq : splitChild? row36647Orientation.signs box36647_4_gram266_run0 0 0 4 6 (-170735203596236) false = box36647_4_gram266_left := by decide +kernel

private def box36647_4_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram266_run0 0 0 4 6 (-170735203596236) true).map Grid.toRows)
private def box36647_4_gram266_right : Option (Grid 11) := box36647_4_gram266_rightRows.map Grid.ofRows
private theorem box36647_4_gram266_right_eq : splitChild? row36647Orientation.signs box36647_4_gram266_run0 0 0 4 6 (-170735203596236) true = box36647_4_gram266_right := by decide +kernel

private def box36647_4_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram266_left.bind (run row36647Orientation.signs 8 0xa0838073a342a042408170618041321081a943a876a5a7958795a1957195985491549562a45261526052a7429542a342504292a1a961405150213120321085a942969276769461949154215491a2a492749243729562a062a4526152954292a1a9618541312081a921a9749642969276769461949864915491a29562615292a1a961425121a9a9649154a4967496746595648654))).map Grid.toRows)
private def box36647_4_gram267_run0 : Option (Grid 11) := box36647_4_gram267_run0Rows.map Grid.ofRows
private theorem box36647_4_gram267_run0_eq : (box36647_4_gram266_left.bind (run row36647Orientation.signs 8 0xa0838073a342a042408170618041321081a943a876a5a7958795a1957195985491549562a45261526052a7429542a342504292a1a961405150213120321085a942969276769461949154215491a2a492749243729562a062a4526152954292a1a9618541312081a921a9749642969276769461949864915491a29562615292a1a961425121a9a9649154a4967496746595648654)) = box36647_4_gram267_run0 := by decide +kernel

private def box36647_4_gram267_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram267_run0.bind (run row36647Orientation.signs 8 0xa0838073a342a042408170618041321081a943a876a5a7958795a1957195985491549562a45261526052a7429542a342504292a1a961405150213120321085a942969276769461949154215491a2a492749243729562a062a4526152954292a1a9618541312081a921a9749642969276769461949864915491a29562615292a1a9614251))).map Grid.toRows)
private def box36647_4_gram267_run8 : Option (Grid 11) := box36647_4_gram267_run8Rows.map Grid.ofRows
private theorem box36647_4_gram267_run8_eq : (box36647_4_gram267_run0.bind (run row36647Orientation.signs 8 0xa0838073a342a042408170618041321081a943a876a5a7958795a1957195985491549562a45261526052a7429542a342504292a1a961405150213120321085a942969276769461949154215491a2a492749243729562a062a4526152954292a1a9618541312081a921a9749642969276769461949864915491a29562615292a1a9614251)) = box36647_4_gram267_run8 := by decide +kernel

private def box36647_4_gram267_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram267_run8.bind (run row36647Orientation.signs 8 0xa0838073a342a042408170618041321081a943a876a5a7958795a1957195985491549562a45261526052a7429542a342504292a1a961405150213120321085a942969276769461949154215491a2a492749243729562a062a4526152954292a1a9618541312081a921a974964296927676946194))).map Grid.toRows)
private def box36647_4_gram267_run16 : Option (Grid 11) := box36647_4_gram267_run16Rows.map Grid.ofRows
private theorem box36647_4_gram267_run16_eq : (box36647_4_gram267_run8.bind (run row36647Orientation.signs 8 0xa0838073a342a042408170618041321081a943a876a5a7958795a1957195985491549562a45261526052a7429542a342504292a1a961405150213120321085a942969276769461949154215491a2a492749243729562a062a4526152954292a1a9618541312081a921a974964296927676946194)) = box36647_4_gram267_run16 := by decide +kernel

private def box36647_4_gram267_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram267_run16.bind (run row36647Orientation.signs 8 0xa0838073a342a042408170618041321081a943a876a5a7958795a1957195985491549562a45261526052a7429542a342504292a1a961405150213120321085a942969276769461949154215491a2a492749243729562a062a4526152954292a1a9618541))).map Grid.toRows)
private def box36647_4_gram267_run24 : Option (Grid 11) := box36647_4_gram267_run24Rows.map Grid.ofRows
private theorem box36647_4_gram267_run24_eq : (box36647_4_gram267_run16.bind (run row36647Orientation.signs 8 0xa0838073a342a042408170618041321081a943a876a5a7958795a1957195985491549562a45261526052a7429542a342504292a1a961405150213120321085a942969276769461949154215491a2a492749243729562a062a4526152954292a1a9618541)) = box36647_4_gram267_run24 := by decide +kernel

private def box36647_4_gram267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram267_run24.bind (run row36647Orientation.signs 8 0xa0838073a342a042408170618041321081a943a876a5a7958795a1957195985491549562a45261526052a7429542a342504292a1a961405150213120321085a942969276769461949154215491a2a49274924372))).map Grid.toRows)
private def box36647_4_gram267_run32 : Option (Grid 11) := box36647_4_gram267_run32Rows.map Grid.ofRows
private theorem box36647_4_gram267_run32_eq : (box36647_4_gram267_run24.bind (run row36647Orientation.signs 8 0xa0838073a342a042408170618041321081a943a876a5a7958795a1957195985491549562a45261526052a7429542a342504292a1a961405150213120321085a942969276769461949154215491a2a49274924372)) = box36647_4_gram267_run32 := by decide +kernel

private def box36647_4_gram267_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram267_run32.bind (run row36647Orientation.signs 8 0xa0838073a342a042408170618041321081a943a876a5a7958795a1957195985491549562a45261526052a7429542a342504292a1a961405150213120321085a942969276))).map Grid.toRows)
private def box36647_4_gram267_run40 : Option (Grid 11) := box36647_4_gram267_run40Rows.map Grid.ofRows
private theorem box36647_4_gram267_run40_eq : (box36647_4_gram267_run32.bind (run row36647Orientation.signs 8 0xa0838073a342a042408170618041321081a943a876a5a7958795a1957195985491549562a45261526052a7429542a342504292a1a961405150213120321085a942969276)) = box36647_4_gram267_run40 := by decide +kernel

private def box36647_4_gram267_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram267_run40.bind (run row36647Orientation.signs 8 0xa0838073a342a042408170618041321081a943a876a5a7958795a1957195985491549562a45261526052a7429542a342504292a1))).map Grid.toRows)
private def box36647_4_gram267_run48 : Option (Grid 11) := box36647_4_gram267_run48Rows.map Grid.ofRows
private theorem box36647_4_gram267_run48_eq : (box36647_4_gram267_run40.bind (run row36647Orientation.signs 8 0xa0838073a342a042408170618041321081a943a876a5a7958795a1957195985491549562a45261526052a7429542a342504292a1)) = box36647_4_gram267_run48 := by decide +kernel

private def box36647_4_gram267_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram267_run48.bind (run row36647Orientation.signs 8 0xa0838073a342a042408170618041321081a943a876a5a7958795a1957195985491549562))).map Grid.toRows)
private def box36647_4_gram267_run56 : Option (Grid 11) := box36647_4_gram267_run56Rows.map Grid.ofRows
private theorem box36647_4_gram267_run56_eq : (box36647_4_gram267_run48.bind (run row36647Orientation.signs 8 0xa0838073a342a042408170618041321081a943a876a5a7958795a1957195985491549562)) = box36647_4_gram267_run56 := by decide +kernel

private def box36647_4_gram267_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram267_run56.bind (run row36647Orientation.signs 8 0xa0838073a342a042408170618041321081a943a8))).map Grid.toRows)
private def box36647_4_gram267_run64 : Option (Grid 11) := box36647_4_gram267_run64Rows.map Grid.ofRows
private theorem box36647_4_gram267_run64_eq : (box36647_4_gram267_run56.bind (run row36647Orientation.signs 8 0xa0838073a342a042408170618041321081a943a8)) = box36647_4_gram267_run64 := by decide +kernel

private def box36647_4_gram267_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram267_run64.bind (run row36647Orientation.signs 2 0xa0838073))).map Grid.toRows)
private def box36647_4_gram267_run72 : Option (Grid 11) := box36647_4_gram267_run72Rows.map Grid.ofRows
private theorem box36647_4_gram267_run72_eq : (box36647_4_gram267_run64.bind (run row36647Orientation.signs 2 0xa0838073)) = box36647_4_gram267_run72 := by decide +kernel

private theorem box36647_4_gram267_run : box36647_4_gram266_left.bind (run row36647Orientation.signs 74 0xa0838073a342a042408170618041321081a943a876a5a7958795a1957195985491549562a45261526052a7429542a342504292a1a961405150213120321085a942969276769461949154215491a2a492749243729562a062a4526152954292a1a9618541312081a921a9749642969276769461949864915491a29562615292a1a961425121a9a9649154a4967496746595648654) = box36647_4_gram267_run72 :=
  run_from_eq row36647Orientation.signs 8 66 0xa0838073a342a042408170618041321081a943a876a5a7958795a1957195985491549562a45261526052a7429542a342504292a1a961405150213120321085a942969276769461949154215491a2a492749243729562a062a4526152954292a1a9618541312081a921a9749642969276769461949864915491a29562615292a1a961425121a9a9649154a4967496746595648654 box36647_4_gram267_run0_eq (run_from_eq row36647Orientation.signs 8 58 0xa0838073a342a042408170618041321081a943a876a5a7958795a1957195985491549562a45261526052a7429542a342504292a1a961405150213120321085a942969276769461949154215491a2a492749243729562a062a4526152954292a1a9618541312081a921a9749642969276769461949864915491a29562615292a1a9614251 box36647_4_gram267_run8_eq (run_from_eq row36647Orientation.signs 8 50 0xa0838073a342a042408170618041321081a943a876a5a7958795a1957195985491549562a45261526052a7429542a342504292a1a961405150213120321085a942969276769461949154215491a2a492749243729562a062a4526152954292a1a9618541312081a921a974964296927676946194 box36647_4_gram267_run16_eq (run_from_eq row36647Orientation.signs 8 42 0xa0838073a342a042408170618041321081a943a876a5a7958795a1957195985491549562a45261526052a7429542a342504292a1a961405150213120321085a942969276769461949154215491a2a492749243729562a062a4526152954292a1a9618541 box36647_4_gram267_run24_eq (run_from_eq row36647Orientation.signs 8 34 0xa0838073a342a042408170618041321081a943a876a5a7958795a1957195985491549562a45261526052a7429542a342504292a1a961405150213120321085a942969276769461949154215491a2a49274924372 box36647_4_gram267_run32_eq (run_from_eq row36647Orientation.signs 8 26 0xa0838073a342a042408170618041321081a943a876a5a7958795a1957195985491549562a45261526052a7429542a342504292a1a961405150213120321085a942969276 box36647_4_gram267_run40_eq (run_from_eq row36647Orientation.signs 8 18 0xa0838073a342a042408170618041321081a943a876a5a7958795a1957195985491549562a45261526052a7429542a342504292a1 box36647_4_gram267_run48_eq (run_from_eq row36647Orientation.signs 8 10 0xa0838073a342a042408170618041321081a943a876a5a7958795a1957195985491549562 box36647_4_gram267_run56_eq (run_from_eq row36647Orientation.signs 8 2 0xa0838073a342a042408170618041321081a943a8 box36647_4_gram267_run64_eq (box36647_4_gram267_run72_eq)))))))))

def box36647_4_gram267 : Tree 11 := .close 74 0xa0838073a342a042408170618041321081a943a876a5a7958795a1957195985491549562a45261526052a7429542a342504292a1a961405150213120321085a942969276769461949154215491a2a492749243729562a062a4526152954292a1a9618541312081a921a9749642969276769461949864915491a29562615292a1a961425121a9a9649154a4967496746595648654
private theorem box36647_4_gram267_checked : box36647_4_gram267.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram266_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram267_run (by decide +kernel)

private def box36647_4_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram266_right.bind (run row36647Orientation.signs 8 0x964292a1425121a942969154956292a1a9616194a96491549564))).map Grid.toRows)
private def box36647_4_gram268_run0 : Option (Grid 11) := box36647_4_gram268_run0Rows.map Grid.ofRows
private theorem box36647_4_gram268_run0_eq : (box36647_4_gram266_right.bind (run row36647Orientation.signs 8 0x964292a1425121a942969154956292a1a9616194a96491549564)) = box36647_4_gram268_run0 := by decide +kernel

private def box36647_4_gram268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram268_run0.bind (run row36647Orientation.signs 5 0x964292a1425121a94296))).map Grid.toRows)
private def box36647_4_gram268_run8 : Option (Grid 11) := box36647_4_gram268_run8Rows.map Grid.ofRows
private theorem box36647_4_gram268_run8_eq : (box36647_4_gram268_run0.bind (run row36647Orientation.signs 5 0x964292a1425121a94296)) = box36647_4_gram268_run8 := by decide +kernel

private theorem box36647_4_gram268_run : box36647_4_gram266_right.bind (run row36647Orientation.signs 13 0x964292a1425121a942969154956292a1a9616194a96491549564) = box36647_4_gram268_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x964292a1425121a942969154956292a1a9616194a96491549564 box36647_4_gram268_run0_eq (box36647_4_gram268_run8_eq)

def box36647_4_gram268 : Tree 11 := .close 13 0x964292a1425121a942969154956292a1a9616194a96491549564
private theorem box36647_4_gram268_checked : box36647_4_gram268.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram266_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram268_run (by decide +kernel)

def box36647_4_gram266 : Tree 11 := .split 3 0x615221a5a265 4 6 (-170735203596236) box36647_4_gram267 box36647_4_gram268
private theorem box36647_4_gram266_checked : box36647_4_gram266.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram265_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram266_run box36647_4_gram266_left_eq box36647_4_gram266_right_eq box36647_4_gram267_checked box36647_4_gram268_checked

private def box36647_4_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram265_right.bind (run row36647Orientation.signs 8 0xa083a3428031a0213120321081a921a943a84296a19598a432a4915491a2a4929562a9429542a34292a1a961425131204296a964925421544372a4524251429621766175715492a17496927676a5a9649154a752a4526152a0524251429795a621a57465a265))).map Grid.toRows)
private def box36647_4_gram269_run0 : Option (Grid 11) := box36647_4_gram269_run0Rows.map Grid.ofRows
private theorem box36647_4_gram269_run0_eq : (box36647_4_gram265_right.bind (run row36647Orientation.signs 8 0xa083a3428031a0213120321081a921a943a84296a19598a432a4915491a2a4929562a9429542a34292a1a961425131204296a964925421544372a4524251429621766175715492a17496927676a5a9649154a752a4526152a0524251429795a621a57465a265)) = box36647_4_gram269_run0 := by decide +kernel

private def box36647_4_gram269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram269_run0.bind (run row36647Orientation.signs 8 0xa083a3428031a0213120321081a921a943a84296a19598a432a4915491a2a4929562a9429542a34292a1a961425131204296a964925421544372a4524251429621766175715492a17496927676a5a9649154a752a452))).map Grid.toRows)
private def box36647_4_gram269_run8 : Option (Grid 11) := box36647_4_gram269_run8Rows.map Grid.ofRows
private theorem box36647_4_gram269_run8_eq : (box36647_4_gram269_run0.bind (run row36647Orientation.signs 8 0xa083a3428031a0213120321081a921a943a84296a19598a432a4915491a2a4929562a9429542a34292a1a961425131204296a964925421544372a4524251429621766175715492a17496927676a5a9649154a752a452)) = box36647_4_gram269_run8 := by decide +kernel

private def box36647_4_gram269_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram269_run8.bind (run row36647Orientation.signs 8 0xa083a3428031a0213120321081a921a943a84296a19598a432a4915491a2a4929562a9429542a34292a1a961425131204296a964925421544372a45242514296217661757154))).map Grid.toRows)
private def box36647_4_gram269_run16 : Option (Grid 11) := box36647_4_gram269_run16Rows.map Grid.ofRows
private theorem box36647_4_gram269_run16_eq : (box36647_4_gram269_run8.bind (run row36647Orientation.signs 8 0xa083a3428031a0213120321081a921a943a84296a19598a432a4915491a2a4929562a9429542a34292a1a961425131204296a964925421544372a45242514296217661757154)) = box36647_4_gram269_run16 := by decide +kernel

private def box36647_4_gram269_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram269_run16.bind (run row36647Orientation.signs 8 0xa083a3428031a0213120321081a921a943a84296a19598a432a4915491a2a4929562a9429542a34292a1a961425131204296a9649254))).map Grid.toRows)
private def box36647_4_gram269_run24 : Option (Grid 11) := box36647_4_gram269_run24Rows.map Grid.ofRows
private theorem box36647_4_gram269_run24_eq : (box36647_4_gram269_run16.bind (run row36647Orientation.signs 8 0xa083a3428031a0213120321081a921a943a84296a19598a432a4915491a2a4929562a9429542a34292a1a961425131204296a9649254)) = box36647_4_gram269_run24 := by decide +kernel

private def box36647_4_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram269_run24.bind (run row36647Orientation.signs 8 0xa083a3428031a0213120321081a921a943a84296a19598a432a4915491a2a4929562a9429542))).map Grid.toRows)
private def box36647_4_gram269_run32 : Option (Grid 11) := box36647_4_gram269_run32Rows.map Grid.ofRows
private theorem box36647_4_gram269_run32_eq : (box36647_4_gram269_run24.bind (run row36647Orientation.signs 8 0xa083a3428031a0213120321081a921a943a84296a19598a432a4915491a2a4929562a9429542)) = box36647_4_gram269_run32 := by decide +kernel

private def box36647_4_gram269_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram269_run32.bind (run row36647Orientation.signs 8 0xa083a3428031a0213120321081a921a943a84296a195))).map Grid.toRows)
private def box36647_4_gram269_run40 : Option (Grid 11) := box36647_4_gram269_run40Rows.map Grid.ofRows
private theorem box36647_4_gram269_run40_eq : (box36647_4_gram269_run32.bind (run row36647Orientation.signs 8 0xa083a3428031a0213120321081a921a943a84296a195)) = box36647_4_gram269_run40 := by decide +kernel

private def box36647_4_gram269_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram269_run40.bind (run row36647Orientation.signs 3 0xa083a3428031))).map Grid.toRows)
private def box36647_4_gram269_run48 : Option (Grid 11) := box36647_4_gram269_run48Rows.map Grid.ofRows
private theorem box36647_4_gram269_run48_eq : (box36647_4_gram269_run40.bind (run row36647Orientation.signs 3 0xa083a3428031)) = box36647_4_gram269_run48 := by decide +kernel

private theorem box36647_4_gram269_run : box36647_4_gram265_right.bind (run row36647Orientation.signs 51 0xa083a3428031a0213120321081a921a943a84296a19598a432a4915491a2a4929562a9429542a34292a1a961425131204296a964925421544372a4524251429621766175715492a17496927676a5a9649154a752a4526152a0524251429795a621a57465a265) = box36647_4_gram269_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0xa083a3428031a0213120321081a921a943a84296a19598a432a4915491a2a4929562a9429542a34292a1a961425131204296a964925421544372a4524251429621766175715492a17496927676a5a9649154a752a4526152a0524251429795a621a57465a265 box36647_4_gram269_run0_eq (run_from_eq row36647Orientation.signs 8 35 0xa083a3428031a0213120321081a921a943a84296a19598a432a4915491a2a4929562a9429542a34292a1a961425131204296a964925421544372a4524251429621766175715492a17496927676a5a9649154a752a452 box36647_4_gram269_run8_eq (run_from_eq row36647Orientation.signs 8 27 0xa083a3428031a0213120321081a921a943a84296a19598a432a4915491a2a4929562a9429542a34292a1a961425131204296a964925421544372a45242514296217661757154 box36647_4_gram269_run16_eq (run_from_eq row36647Orientation.signs 8 19 0xa083a3428031a0213120321081a921a943a84296a19598a432a4915491a2a4929562a9429542a34292a1a961425131204296a9649254 box36647_4_gram269_run24_eq (run_from_eq row36647Orientation.signs 8 11 0xa083a3428031a0213120321081a921a943a84296a19598a432a4915491a2a4929562a9429542 box36647_4_gram269_run32_eq (run_from_eq row36647Orientation.signs 8 3 0xa083a3428031a0213120321081a921a943a84296a195 box36647_4_gram269_run40_eq (box36647_4_gram269_run48_eq))))))

def box36647_4_gram269 : Tree 11 := .close 51 0xa083a3428031a0213120321081a921a943a84296a19598a432a4915491a2a4929562a9429542a34292a1a961425131204296a964925421544372a4524251429621766175715492a17496927676a5a9649154a752a4526152a0524251429795a621a57465a265
private theorem box36647_4_gram269_checked : box36647_4_gram269.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram265_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram269_run (by decide +kernel)

def box36647_4_gram265 : Tree 11 := .split 0 0x0 5 6 (170735203596235) box36647_4_gram266 box36647_4_gram269
private theorem box36647_4_gram265_checked : box36647_4_gram265.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram253_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram265_run box36647_4_gram265_left_eq box36647_4_gram265_right_eq box36647_4_gram266_checked box36647_4_gram269_checked

def box36647_4_gram253 : Tree 11 := .split 7 0x5062605250626052927650627652 4 5 (68207780939866) box36647_4_gram254 box36647_4_gram265
theorem box36647_4_gram253_checked : box36647_4_gram253.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram209_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram253_run box36647_4_gram253_left_eq box36647_4_gram253_right_eq box36647_4_gram254_checked box36647_4_gram265_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
