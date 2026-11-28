module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_13_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram231_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_13_gram255_run0 : Option (Grid 11) := box36647_13_gram255_run0Rows.map Grid.ofRows
private theorem box36647_13_gram255_run0_eq : (box36647_13_gram231_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_13_gram255_run0 := by decide +kernel

private theorem box36647_13_gram255_run : box36647_13_gram231_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_13_gram255_run0 :=
  box36647_13_gram255_run0_eq

private def box36647_13_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram255_run0 0 0 4 5 (88835589508000) false).map Grid.toRows)
private def box36647_13_gram255_left : Option (Grid 11) := box36647_13_gram255_leftRows.map Grid.ofRows
private theorem box36647_13_gram255_left_eq : splitChild? row36647Orientation.signs box36647_13_gram255_run0 0 0 4 5 (88835589508000) false = box36647_13_gram255_left := by decide +kernel

private def box36647_13_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram255_run0 0 0 4 5 (88835589508000) true).map Grid.toRows)
private def box36647_13_gram255_right : Option (Grid 11) := box36647_13_gram255_rightRows.map Grid.ofRows
private theorem box36647_13_gram255_right_eq : splitChild? row36647Orientation.signs box36647_13_gram255_run0 0 0 4 5 (88835589508000) true = box36647_13_gram255_right := by decide +kernel

private def box36647_13_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram255_left.bind (run row36647Orientation.signs 8 0xa0525042425150212154425121a66194915442a6a4659564))).map Grid.toRows)
private def box36647_13_gram256_run0 : Option (Grid 11) := box36647_13_gram256_run0Rows.map Grid.ofRows
private theorem box36647_13_gram256_run0_eq : (box36647_13_gram255_left.bind (run row36647Orientation.signs 8 0xa0525042425150212154425121a66194915442a6a4659564)) = box36647_13_gram256_run0 := by decide +kernel

private def box36647_13_gram256_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram256_run0.bind (run row36647Orientation.signs 4 0xa052504242515021))).map Grid.toRows)
private def box36647_13_gram256_run8 : Option (Grid 11) := box36647_13_gram256_run8Rows.map Grid.ofRows
private theorem box36647_13_gram256_run8_eq : (box36647_13_gram256_run0.bind (run row36647Orientation.signs 4 0xa052504242515021)) = box36647_13_gram256_run8 := by decide +kernel

private theorem box36647_13_gram256_run : box36647_13_gram255_left.bind (run row36647Orientation.signs 12 0xa0525042425150212154425121a66194915442a6a4659564) = box36647_13_gram256_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0xa0525042425150212154425121a66194915442a6a4659564 box36647_13_gram256_run0_eq (box36647_13_gram256_run8_eq)

private def box36647_13_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram256_run8 0 0 5 6 (88835589508000) false).map Grid.toRows)
private def box36647_13_gram256_left : Option (Grid 11) := box36647_13_gram256_leftRows.map Grid.ofRows
private theorem box36647_13_gram256_left_eq : splitChild? row36647Orientation.signs box36647_13_gram256_run8 0 0 5 6 (88835589508000) false = box36647_13_gram256_left := by decide +kernel

private def box36647_13_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram256_run8 0 0 5 6 (88835589508000) true).map Grid.toRows)
private def box36647_13_gram256_right : Option (Grid 11) := box36647_13_gram256_rightRows.map Grid.ofRows
private theorem box36647_13_gram256_right_eq : splitChild? row36647Orientation.signs box36647_13_gram256_run8 0 0 5 6 (88835589508000) true = box36647_13_gram256_right := by decide +kernel

private def box36647_13_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram256_left.bind (run row36647Orientation.signs 3 0xa26571656152))).map Grid.toRows)
private def box36647_13_gram257_run0 : Option (Grid 11) := box36647_13_gram257_run0Rows.map Grid.ofRows
private theorem box36647_13_gram257_run0_eq : (box36647_13_gram256_left.bind (run row36647Orientation.signs 3 0xa26571656152)) = box36647_13_gram257_run0 := by decide +kernel

private theorem box36647_13_gram257_run : box36647_13_gram256_left.bind (run row36647Orientation.signs 3 0xa26571656152) = box36647_13_gram257_run0 :=
  box36647_13_gram257_run0_eq

private def box36647_13_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram257_run0 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram257_left : Option (Grid 11) := box36647_13_gram257_leftRows.map Grid.ofRows
private theorem box36647_13_gram257_left_eq : splitChild? row36647Orientation.signs box36647_13_gram257_run0 0 0 4 6 (-187858038704700) false = box36647_13_gram257_left := by decide +kernel

private def box36647_13_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram257_run0 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram257_right : Option (Grid 11) := box36647_13_gram257_rightRows.map Grid.ofRows
private theorem box36647_13_gram257_right_eq : splitChild? row36647Orientation.signs box36647_13_gram257_run0 0 0 4 6 (-187858038704700) true = box36647_13_gram257_right := by decide +kernel

private def box36647_13_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram257_left.bind (run row36647Orientation.signs 6 0x765442a67495a46586949564))).map Grid.toRows)
private def box36647_13_gram258_run0 : Option (Grid 11) := box36647_13_gram258_run0Rows.map Grid.ofRows
private theorem box36647_13_gram258_run0_eq : (box36647_13_gram257_left.bind (run row36647Orientation.signs 6 0x765442a67495a46586949564)) = box36647_13_gram258_run0 := by decide +kernel

private theorem box36647_13_gram258_run : box36647_13_gram257_left.bind (run row36647Orientation.signs 6 0x765442a67495a46586949564) = box36647_13_gram258_run0 :=
  box36647_13_gram258_run0_eq

private def box36647_13_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram258_run0 0 0 4 5 (82646686433206) false).map Grid.toRows)
private def box36647_13_gram258_left : Option (Grid 11) := box36647_13_gram258_leftRows.map Grid.ofRows
private theorem box36647_13_gram258_left_eq : splitChild? row36647Orientation.signs box36647_13_gram258_run0 0 0 4 5 (82646686433206) false = box36647_13_gram258_left := by decide +kernel

private def box36647_13_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram258_run0 0 0 4 5 (82646686433206) true).map Grid.toRows)
private def box36647_13_gram258_right : Option (Grid 11) := box36647_13_gram258_rightRows.map Grid.ofRows
private theorem box36647_13_gram258_right_eq : splitChild? row36647Orientation.signs box36647_13_gram258_run0 0 0 4 5 (82646686433206) true = box36647_13_gram258_right := by decide +kernel

private def box36647_13_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram258_left.bind (run row36647Orientation.signs 8 0x8742873282703270873080a990a8a09842a6a475a765a0657065a0849054708380739072807260726052874276917451804170215021712082a981a998649254715421547083749287427042a9614051804181a982a642a672a5a76586a4986492549154a4525042a7917691a9614051502142a674957195a465a165216586a49564915461544251))).map Grid.toRows)
private def box36647_13_gram259_run0 : Option (Grid 11) := box36647_13_gram259_run0Rows.map Grid.ofRows
private theorem box36647_13_gram259_run0_eq : (box36647_13_gram258_left.bind (run row36647Orientation.signs 8 0x8742873282703270873080a990a8a09842a6a475a765a0657065a0849054708380739072807260726052874276917451804170215021712082a981a998649254715421547083749287427042a9614051804181a982a642a672a5a76586a4986492549154a4525042a7917691a9614051502142a674957195a465a165216586a49564915461544251)) = box36647_13_gram259_run0 := by decide +kernel

private def box36647_13_gram259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram259_run0.bind (run row36647Orientation.signs 8 0x8742873282703270873080a990a8a09842a6a475a765a0657065a0849054708380739072807260726052874276917451804170215021712082a981a998649254715421547083749287427042a9614051804181a982a642a672a5a76586a4986492549154a4525042a7917691a9614051502142a674957195))).map Grid.toRows)
private def box36647_13_gram259_run8 : Option (Grid 11) := box36647_13_gram259_run8Rows.map Grid.ofRows
private theorem box36647_13_gram259_run8_eq : (box36647_13_gram259_run0.bind (run row36647Orientation.signs 8 0x8742873282703270873080a990a8a09842a6a475a765a0657065a0849054708380739072807260726052874276917451804170215021712082a981a998649254715421547083749287427042a9614051804181a982a642a672a5a76586a4986492549154a4525042a7917691a9614051502142a674957195)) = box36647_13_gram259_run8 := by decide +kernel

private def box36647_13_gram259_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram259_run8.bind (run row36647Orientation.signs 8 0x8742873282703270873080a990a8a09842a6a475a765a0657065a0849054708380739072807260726052874276917451804170215021712082a981a998649254715421547083749287427042a9614051804181a982a642a672a5a76586a4986492549154a4525042))).map Grid.toRows)
private def box36647_13_gram259_run16 : Option (Grid 11) := box36647_13_gram259_run16Rows.map Grid.ofRows
private theorem box36647_13_gram259_run16_eq : (box36647_13_gram259_run8.bind (run row36647Orientation.signs 8 0x8742873282703270873080a990a8a09842a6a475a765a0657065a0849054708380739072807260726052874276917451804170215021712082a981a998649254715421547083749287427042a9614051804181a982a642a672a5a76586a4986492549154a4525042)) = box36647_13_gram259_run16 := by decide +kernel

private def box36647_13_gram259_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram259_run16.bind (run row36647Orientation.signs 8 0x8742873282703270873080a990a8a09842a6a475a765a0657065a0849054708380739072807260726052874276917451804170215021712082a981a998649254715421547083749287427042a9614051804181a982a642a6))).map Grid.toRows)
private def box36647_13_gram259_run24 : Option (Grid 11) := box36647_13_gram259_run24Rows.map Grid.ofRows
private theorem box36647_13_gram259_run24_eq : (box36647_13_gram259_run16.bind (run row36647Orientation.signs 8 0x8742873282703270873080a990a8a09842a6a475a765a0657065a0849054708380739072807260726052874276917451804170215021712082a981a998649254715421547083749287427042a9614051804181a982a642a6)) = box36647_13_gram259_run24 := by decide +kernel

private def box36647_13_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram259_run24.bind (run row36647Orientation.signs 8 0x8742873282703270873080a990a8a09842a6a475a765a0657065a0849054708380739072807260726052874276917451804170215021712082a981a9986492547154215470837492))).map Grid.toRows)
private def box36647_13_gram259_run32 : Option (Grid 11) := box36647_13_gram259_run32Rows.map Grid.ofRows
private theorem box36647_13_gram259_run32_eq : (box36647_13_gram259_run24.bind (run row36647Orientation.signs 8 0x8742873282703270873080a990a8a09842a6a475a765a0657065a0849054708380739072807260726052874276917451804170215021712082a981a9986492547154215470837492)) = box36647_13_gram259_run32 := by decide +kernel

private def box36647_13_gram259_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram259_run32.bind (run row36647Orientation.signs 8 0x8742873282703270873080a990a8a09842a6a475a765a0657065a08490547083807390728072607260528742769174518041702150217120))).map Grid.toRows)
private def box36647_13_gram259_run40 : Option (Grid 11) := box36647_13_gram259_run40Rows.map Grid.ofRows
private theorem box36647_13_gram259_run40_eq : (box36647_13_gram259_run32.bind (run row36647Orientation.signs 8 0x8742873282703270873080a990a8a09842a6a475a765a0657065a08490547083807390728072607260528742769174518041702150217120)) = box36647_13_gram259_run40 := by decide +kernel

private def box36647_13_gram259_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram259_run40.bind (run row36647Orientation.signs 8 0x8742873282703270873080a990a8a09842a6a475a765a0657065a084905470838073907280726072))).map Grid.toRows)
private def box36647_13_gram259_run48 : Option (Grid 11) := box36647_13_gram259_run48Rows.map Grid.ofRows
private theorem box36647_13_gram259_run48_eq : (box36647_13_gram259_run40.bind (run row36647Orientation.signs 8 0x8742873282703270873080a990a8a09842a6a475a765a0657065a084905470838073907280726072)) = box36647_13_gram259_run48 := by decide +kernel

private def box36647_13_gram259_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram259_run48.bind (run row36647Orientation.signs 8 0x8742873282703270873080a990a8a09842a6a475a765a065))).map Grid.toRows)
private def box36647_13_gram259_run56 : Option (Grid 11) := box36647_13_gram259_run56Rows.map Grid.ofRows
private theorem box36647_13_gram259_run56_eq : (box36647_13_gram259_run48.bind (run row36647Orientation.signs 8 0x8742873282703270873080a990a8a09842a6a475a765a065)) = box36647_13_gram259_run56 := by decide +kernel

private def box36647_13_gram259_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram259_run56.bind (run row36647Orientation.signs 4 0x8742873282703270))).map Grid.toRows)
private def box36647_13_gram259_run64 : Option (Grid 11) := box36647_13_gram259_run64Rows.map Grid.ofRows
private theorem box36647_13_gram259_run64_eq : (box36647_13_gram259_run56.bind (run row36647Orientation.signs 4 0x8742873282703270)) = box36647_13_gram259_run64 := by decide +kernel

private theorem box36647_13_gram259_run : box36647_13_gram258_left.bind (run row36647Orientation.signs 68 0x8742873282703270873080a990a8a09842a6a475a765a0657065a0849054708380739072807260726052874276917451804170215021712082a981a998649254715421547083749287427042a9614051804181a982a642a672a5a76586a4986492549154a4525042a7917691a9614051502142a674957195a465a165216586a49564915461544251) = box36647_13_gram259_run64 :=
  run_from_eq row36647Orientation.signs 8 60 0x8742873282703270873080a990a8a09842a6a475a765a0657065a0849054708380739072807260726052874276917451804170215021712082a981a998649254715421547083749287427042a9614051804181a982a642a672a5a76586a4986492549154a4525042a7917691a9614051502142a674957195a465a165216586a49564915461544251 box36647_13_gram259_run0_eq (run_from_eq row36647Orientation.signs 8 52 0x8742873282703270873080a990a8a09842a6a475a765a0657065a0849054708380739072807260726052874276917451804170215021712082a981a998649254715421547083749287427042a9614051804181a982a642a672a5a76586a4986492549154a4525042a7917691a9614051502142a674957195 box36647_13_gram259_run8_eq (run_from_eq row36647Orientation.signs 8 44 0x8742873282703270873080a990a8a09842a6a475a765a0657065a0849054708380739072807260726052874276917451804170215021712082a981a998649254715421547083749287427042a9614051804181a982a642a672a5a76586a4986492549154a4525042 box36647_13_gram259_run16_eq (run_from_eq row36647Orientation.signs 8 36 0x8742873282703270873080a990a8a09842a6a475a765a0657065a0849054708380739072807260726052874276917451804170215021712082a981a998649254715421547083749287427042a9614051804181a982a642a6 box36647_13_gram259_run24_eq (run_from_eq row36647Orientation.signs 8 28 0x8742873282703270873080a990a8a09842a6a475a765a0657065a0849054708380739072807260726052874276917451804170215021712082a981a9986492547154215470837492 box36647_13_gram259_run32_eq (run_from_eq row36647Orientation.signs 8 20 0x8742873282703270873080a990a8a09842a6a475a765a0657065a08490547083807390728072607260528742769174518041702150217120 box36647_13_gram259_run40_eq (run_from_eq row36647Orientation.signs 8 12 0x8742873282703270873080a990a8a09842a6a475a765a0657065a084905470838073907280726072 box36647_13_gram259_run48_eq (run_from_eq row36647Orientation.signs 8 4 0x8742873282703270873080a990a8a09842a6a475a765a065 box36647_13_gram259_run56_eq (box36647_13_gram259_run64_eq))))))))

def box36647_13_gram259 : Tree 11 := .close 68 0x8742873282703270873080a990a8a09842a6a475a765a0657065a0849054708380739072807260726052874276917451804170215021712082a981a998649254715421547083749287427042a9614051804181a982a642a672a5a76586a4986492549154a4525042a7917691a9614051502142a674957195a465a165216586a49564915461544251
private theorem box36647_13_gram259_checked : box36647_13_gram259.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram258_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram259_run (by decide +kernel)

private def box36647_13_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram258_right.bind (run row36647Orientation.signs 8 0x20844083827380734372807287428732706132708730821082a981a942a6a475a7657465716570659864925470838073607276917061745140518041712081a97165706586a47083a4526052874250427691a96140518041502181a942a672a5a7659864915471542154a452a7917691a9614051502182a642a674957195a465a165216586a49564825491546154a4524251))).map Grid.toRows)
private def box36647_13_gram260_run0 : Option (Grid 11) := box36647_13_gram260_run0Rows.map Grid.ofRows
private theorem box36647_13_gram260_run0_eq : (box36647_13_gram258_right.bind (run row36647Orientation.signs 8 0x20844083827380734372807287428732706132708730821082a981a942a6a475a7657465716570659864925470838073607276917061745140518041712081a97165706586a47083a4526052874250427691a96140518041502181a942a672a5a7659864915471542154a452a7917691a9614051502182a642a674957195a465a165216586a49564825491546154a4524251)) = box36647_13_gram260_run0 := by decide +kernel

private def box36647_13_gram260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram260_run0.bind (run row36647Orientation.signs 8 0x20844083827380734372807287428732706132708730821082a981a942a6a475a7657465716570659864925470838073607276917061745140518041712081a97165706586a47083a4526052874250427691a96140518041502181a942a672a5a7659864915471542154a452a7917691a9614051502182a642a674957195a465a165))).map Grid.toRows)
private def box36647_13_gram260_run8 : Option (Grid 11) := box36647_13_gram260_run8Rows.map Grid.ofRows
private theorem box36647_13_gram260_run8_eq : (box36647_13_gram260_run0.bind (run row36647Orientation.signs 8 0x20844083827380734372807287428732706132708730821082a981a942a6a475a7657465716570659864925470838073607276917061745140518041712081a97165706586a47083a4526052874250427691a96140518041502181a942a672a5a7659864915471542154a452a7917691a9614051502182a642a674957195a465a165)) = box36647_13_gram260_run8 := by decide +kernel

private def box36647_13_gram260_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram260_run8.bind (run row36647Orientation.signs 8 0x20844083827380734372807287428732706132708730821082a981a942a6a475a7657465716570659864925470838073607276917061745140518041712081a97165706586a47083a4526052874250427691a96140518041502181a942a672a5a7659864915471542154a452a7917691a961))).map Grid.toRows)
private def box36647_13_gram260_run16 : Option (Grid 11) := box36647_13_gram260_run16Rows.map Grid.ofRows
private theorem box36647_13_gram260_run16_eq : (box36647_13_gram260_run8.bind (run row36647Orientation.signs 8 0x20844083827380734372807287428732706132708730821082a981a942a6a475a7657465716570659864925470838073607276917061745140518041712081a97165706586a47083a4526052874250427691a96140518041502181a942a672a5a7659864915471542154a452a7917691a961)) = box36647_13_gram260_run16 := by decide +kernel

private def box36647_13_gram260_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram260_run16.bind (run row36647Orientation.signs 8 0x20844083827380734372807287428732706132708730821082a981a942a6a475a7657465716570659864925470838073607276917061745140518041712081a97165706586a47083a4526052874250427691a96140518041502181a942a672a5a765))).map Grid.toRows)
private def box36647_13_gram260_run24 : Option (Grid 11) := box36647_13_gram260_run24Rows.map Grid.ofRows
private theorem box36647_13_gram260_run24_eq : (box36647_13_gram260_run16.bind (run row36647Orientation.signs 8 0x20844083827380734372807287428732706132708730821082a981a942a6a475a7657465716570659864925470838073607276917061745140518041712081a97165706586a47083a4526052874250427691a96140518041502181a942a672a5a765)) = box36647_13_gram260_run24 := by decide +kernel

private def box36647_13_gram260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram260_run24.bind (run row36647Orientation.signs 8 0x20844083827380734372807287428732706132708730821082a981a942a6a475a7657465716570659864925470838073607276917061745140518041712081a97165706586a47083a4526052874250427691))).map Grid.toRows)
private def box36647_13_gram260_run32 : Option (Grid 11) := box36647_13_gram260_run32Rows.map Grid.ofRows
private theorem box36647_13_gram260_run32_eq : (box36647_13_gram260_run24.bind (run row36647Orientation.signs 8 0x20844083827380734372807287428732706132708730821082a981a942a6a475a7657465716570659864925470838073607276917061745140518041712081a97165706586a47083a4526052874250427691)) = box36647_13_gram260_run32 := by decide +kernel

private def box36647_13_gram260_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram260_run32.bind (run row36647Orientation.signs 8 0x20844083827380734372807287428732706132708730821082a981a942a6a475a7657465716570659864925470838073607276917061745140518041712081a97165))).map Grid.toRows)
private def box36647_13_gram260_run40 : Option (Grid 11) := box36647_13_gram260_run40Rows.map Grid.ofRows
private theorem box36647_13_gram260_run40_eq : (box36647_13_gram260_run32.bind (run row36647Orientation.signs 8 0x20844083827380734372807287428732706132708730821082a981a942a6a475a7657465716570659864925470838073607276917061745140518041712081a97165)) = box36647_13_gram260_run40 := by decide +kernel

private def box36647_13_gram260_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram260_run40.bind (run row36647Orientation.signs 8 0x20844083827380734372807287428732706132708730821082a981a942a6a475a76574657165706598649254708380736072))).map Grid.toRows)
private def box36647_13_gram260_run48 : Option (Grid 11) := box36647_13_gram260_run48Rows.map Grid.ofRows
private theorem box36647_13_gram260_run48_eq : (box36647_13_gram260_run40.bind (run row36647Orientation.signs 8 0x20844083827380734372807287428732706132708730821082a981a942a6a475a76574657165706598649254708380736072)) = box36647_13_gram260_run48 := by decide +kernel

private def box36647_13_gram260_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram260_run48.bind (run row36647Orientation.signs 8 0x20844083827380734372807287428732706132708730821082a981a942a6a475a765))).map Grid.toRows)
private def box36647_13_gram260_run56 : Option (Grid 11) := box36647_13_gram260_run56Rows.map Grid.ofRows
private theorem box36647_13_gram260_run56_eq : (box36647_13_gram260_run48.bind (run row36647Orientation.signs 8 0x20844083827380734372807287428732706132708730821082a981a942a6a475a765)) = box36647_13_gram260_run56 := by decide +kernel

private def box36647_13_gram260_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram260_run56.bind (run row36647Orientation.signs 8 0x208440838273807343728072874287327061))).map Grid.toRows)
private def box36647_13_gram260_run64 : Option (Grid 11) := box36647_13_gram260_run64Rows.map Grid.ofRows
private theorem box36647_13_gram260_run64_eq : (box36647_13_gram260_run56.bind (run row36647Orientation.signs 8 0x208440838273807343728072874287327061)) = box36647_13_gram260_run64 := by decide +kernel

private def box36647_13_gram260_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram260_run64.bind (run row36647Orientation.signs 1 0x2084))).map Grid.toRows)
private def box36647_13_gram260_run72 : Option (Grid 11) := box36647_13_gram260_run72Rows.map Grid.ofRows
private theorem box36647_13_gram260_run72_eq : (box36647_13_gram260_run64.bind (run row36647Orientation.signs 1 0x2084)) = box36647_13_gram260_run72 := by decide +kernel

private theorem box36647_13_gram260_run : box36647_13_gram258_right.bind (run row36647Orientation.signs 73 0x20844083827380734372807287428732706132708730821082a981a942a6a475a7657465716570659864925470838073607276917061745140518041712081a97165706586a47083a4526052874250427691a96140518041502181a942a672a5a7659864915471542154a452a7917691a9614051502182a642a674957195a465a165216586a49564825491546154a4524251) = box36647_13_gram260_run72 :=
  run_from_eq row36647Orientation.signs 8 65 0x20844083827380734372807287428732706132708730821082a981a942a6a475a7657465716570659864925470838073607276917061745140518041712081a97165706586a47083a4526052874250427691a96140518041502181a942a672a5a7659864915471542154a452a7917691a9614051502182a642a674957195a465a165216586a49564825491546154a4524251 box36647_13_gram260_run0_eq (run_from_eq row36647Orientation.signs 8 57 0x20844083827380734372807287428732706132708730821082a981a942a6a475a7657465716570659864925470838073607276917061745140518041712081a97165706586a47083a4526052874250427691a96140518041502181a942a672a5a7659864915471542154a452a7917691a9614051502182a642a674957195a465a165 box36647_13_gram260_run8_eq (run_from_eq row36647Orientation.signs 8 49 0x20844083827380734372807287428732706132708730821082a981a942a6a475a7657465716570659864925470838073607276917061745140518041712081a97165706586a47083a4526052874250427691a96140518041502181a942a672a5a7659864915471542154a452a7917691a961 box36647_13_gram260_run16_eq (run_from_eq row36647Orientation.signs 8 41 0x20844083827380734372807287428732706132708730821082a981a942a6a475a7657465716570659864925470838073607276917061745140518041712081a97165706586a47083a4526052874250427691a96140518041502181a942a672a5a765 box36647_13_gram260_run24_eq (run_from_eq row36647Orientation.signs 8 33 0x20844083827380734372807287428732706132708730821082a981a942a6a475a7657465716570659864925470838073607276917061745140518041712081a97165706586a47083a4526052874250427691 box36647_13_gram260_run32_eq (run_from_eq row36647Orientation.signs 8 25 0x20844083827380734372807287428732706132708730821082a981a942a6a475a7657465716570659864925470838073607276917061745140518041712081a97165 box36647_13_gram260_run40_eq (run_from_eq row36647Orientation.signs 8 17 0x20844083827380734372807287428732706132708730821082a981a942a6a475a76574657165706598649254708380736072 box36647_13_gram260_run48_eq (run_from_eq row36647Orientation.signs 8 9 0x20844083827380734372807287428732706132708730821082a981a942a6a475a765 box36647_13_gram260_run56_eq (run_from_eq row36647Orientation.signs 8 1 0x208440838273807343728072874287327061 box36647_13_gram260_run64_eq (box36647_13_gram260_run72_eq)))))))))

def box36647_13_gram260 : Tree 11 := .close 73 0x20844083827380734372807287428732706132708730821082a981a942a6a475a7657465716570659864925470838073607276917061745140518041712081a97165706586a47083a4526052874250427691a96140518041502181a942a672a5a7659864915471542154a452a7917691a9614051502182a642a674957195a465a165216586a49564825491546154a4524251
private theorem box36647_13_gram260_checked : box36647_13_gram260.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram258_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram260_run (by decide +kernel)

def box36647_13_gram258 : Tree 11 := .split 6 0x765442a67495a46586949564 4 5 (82646686433206) box36647_13_gram259 box36647_13_gram260
private theorem box36647_13_gram258_checked : box36647_13_gram258.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram257_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram258_run box36647_13_gram258_left_eq box36647_13_gram258_right_eq box36647_13_gram259_checked box36647_13_gram260_checked

private def box36647_13_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram257_right.bind (run row36647Orientation.signs 3 0x546165416154))).map Grid.toRows)
private def box36647_13_gram261_run0 : Option (Grid 11) := box36647_13_gram261_run0Rows.map Grid.ofRows
private theorem box36647_13_gram261_run0_eq : (box36647_13_gram257_right.bind (run row36647Orientation.signs 3 0x546165416154)) = box36647_13_gram261_run0 := by decide +kernel

private theorem box36647_13_gram261_run : box36647_13_gram257_right.bind (run row36647Orientation.signs 3 0x546165416154) = box36647_13_gram261_run0 :=
  box36647_13_gram261_run0_eq

def box36647_13_gram261 : Tree 11 := .close 3 0x546165416154
private theorem box36647_13_gram261_checked : box36647_13_gram261.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram257_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram261_run (by decide +kernel)

def box36647_13_gram257 : Tree 11 := .split 3 0xa26571656152 4 6 (-187858038704700) box36647_13_gram258 box36647_13_gram261
private theorem box36647_13_gram257_checked : box36647_13_gram257.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram256_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram257_run box36647_13_gram257_left_eq box36647_13_gram257_right_eq box36647_13_gram258_checked box36647_13_gram261_checked

private def box36647_13_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram256_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_13_gram262_run0 : Option (Grid 11) := box36647_13_gram262_run0Rows.map Grid.ofRows
private theorem box36647_13_gram262_run0_eq : (box36647_13_gram256_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_13_gram262_run0 := by decide +kernel

private theorem box36647_13_gram262_run : box36647_13_gram256_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_13_gram262_run0 :=
  box36647_13_gram262_run0_eq

private def box36647_13_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram262_run0 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram262_left : Option (Grid 11) := box36647_13_gram262_leftRows.map Grid.ofRows
private theorem box36647_13_gram262_left_eq : splitChild? row36647Orientation.signs box36647_13_gram262_run0 0 0 4 6 (-187858038704700) false = box36647_13_gram262_left := by decide +kernel

private def box36647_13_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram262_run0 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram262_right : Option (Grid 11) := box36647_13_gram262_rightRows.map Grid.ofRows
private theorem box36647_13_gram262_right_eq : splitChild? row36647Orientation.signs box36647_13_gram262_run0 0 0 4 6 (-187858038704700) true = box36647_13_gram262_right := by decide +kernel

private def box36647_13_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram262_left.bind (run row36647Orientation.signs 3 0x915495648654))).map Grid.toRows)
private def box36647_13_gram263_run0 : Option (Grid 11) := box36647_13_gram263_run0Rows.map Grid.ofRows
private theorem box36647_13_gram263_run0_eq : (box36647_13_gram262_left.bind (run row36647Orientation.signs 3 0x915495648654)) = box36647_13_gram263_run0 := by decide +kernel

private theorem box36647_13_gram263_run : box36647_13_gram262_left.bind (run row36647Orientation.signs 3 0x915495648654) = box36647_13_gram263_run0 :=
  box36647_13_gram263_run0_eq

private def box36647_13_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram263_run0 0 0 5 6 (95024492582794) false).map Grid.toRows)
private def box36647_13_gram263_left : Option (Grid 11) := box36647_13_gram263_leftRows.map Grid.ofRows
private theorem box36647_13_gram263_left_eq : splitChild? row36647Orientation.signs box36647_13_gram263_run0 0 0 5 6 (95024492582794) false = box36647_13_gram263_left := by decide +kernel

private def box36647_13_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram263_run0 0 0 5 6 (95024492582794) true).map Grid.toRows)
private def box36647_13_gram263_right : Option (Grid 11) := box36647_13_gram263_rightRows.map Grid.ofRows
private theorem box36647_13_gram263_right_eq : splitChild? row36647Orientation.signs box36647_13_gram263_run0 0 0 5 6 (95024492582794) true = box36647_13_gram263_right := by decide +kernel

private def box36647_13_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram263_left.bind (run row36647Orientation.signs 8 0x742040a8a0847083807387427042405174925061804182a981a992a6927672a5a76598a4a4526052a7917691a96176514051a021502182a642a674957195a465a265a1652165956461546152))).map Grid.toRows)
private def box36647_13_gram264_run0 : Option (Grid 11) := box36647_13_gram264_run0Rows.map Grid.ofRows
private theorem box36647_13_gram264_run0_eq : (box36647_13_gram263_left.bind (run row36647Orientation.signs 8 0x742040a8a0847083807387427042405174925061804182a981a992a6927672a5a76598a4a4526052a7917691a96176514051a021502182a642a674957195a465a265a1652165956461546152)) = box36647_13_gram264_run0 := by decide +kernel

private def box36647_13_gram264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram264_run0.bind (run row36647Orientation.signs 8 0x742040a8a0847083807387427042405174925061804182a981a992a6927672a5a76598a4a4526052a7917691a96176514051a021502182a642a67495))).map Grid.toRows)
private def box36647_13_gram264_run8 : Option (Grid 11) := box36647_13_gram264_run8Rows.map Grid.ofRows
private theorem box36647_13_gram264_run8_eq : (box36647_13_gram264_run0.bind (run row36647Orientation.signs 8 0x742040a8a0847083807387427042405174925061804182a981a992a6927672a5a76598a4a4526052a7917691a96176514051a021502182a642a67495)) = box36647_13_gram264_run8 := by decide +kernel

private def box36647_13_gram264_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram264_run8.bind (run row36647Orientation.signs 8 0x742040a8a0847083807387427042405174925061804182a981a992a6927672a5a76598a4a4526052a7917691))).map Grid.toRows)
private def box36647_13_gram264_run16 : Option (Grid 11) := box36647_13_gram264_run16Rows.map Grid.ofRows
private theorem box36647_13_gram264_run16_eq : (box36647_13_gram264_run8.bind (run row36647Orientation.signs 8 0x742040a8a0847083807387427042405174925061804182a981a992a6927672a5a76598a4a4526052a7917691)) = box36647_13_gram264_run16 := by decide +kernel

private def box36647_13_gram264_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram264_run16.bind (run row36647Orientation.signs 8 0x742040a8a0847083807387427042405174925061804182a981a992a6))).map Grid.toRows)
private def box36647_13_gram264_run24 : Option (Grid 11) := box36647_13_gram264_run24Rows.map Grid.ofRows
private theorem box36647_13_gram264_run24_eq : (box36647_13_gram264_run16.bind (run row36647Orientation.signs 8 0x742040a8a0847083807387427042405174925061804182a981a992a6)) = box36647_13_gram264_run24 := by decide +kernel

private def box36647_13_gram264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram264_run24.bind (run row36647Orientation.signs 6 0x742040a8a084708380738742))).map Grid.toRows)
private def box36647_13_gram264_run32 : Option (Grid 11) := box36647_13_gram264_run32Rows.map Grid.ofRows
private theorem box36647_13_gram264_run32_eq : (box36647_13_gram264_run24.bind (run row36647Orientation.signs 6 0x742040a8a084708380738742)) = box36647_13_gram264_run32 := by decide +kernel

private theorem box36647_13_gram264_run : box36647_13_gram263_left.bind (run row36647Orientation.signs 38 0x742040a8a0847083807387427042405174925061804182a981a992a6927672a5a76598a4a4526052a7917691a96176514051a021502182a642a674957195a465a265a1652165956461546152) = box36647_13_gram264_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x742040a8a0847083807387427042405174925061804182a981a992a6927672a5a76598a4a4526052a7917691a96176514051a021502182a642a674957195a465a265a1652165956461546152 box36647_13_gram264_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x742040a8a0847083807387427042405174925061804182a981a992a6927672a5a76598a4a4526052a7917691a96176514051a021502182a642a67495 box36647_13_gram264_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x742040a8a0847083807387427042405174925061804182a981a992a6927672a5a76598a4a4526052a7917691 box36647_13_gram264_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x742040a8a0847083807387427042405174925061804182a981a992a6 box36647_13_gram264_run24_eq (box36647_13_gram264_run32_eq))))

def box36647_13_gram264 : Tree 11 := .close 38 0x742040a8a0847083807387427042405174925061804182a981a992a6927672a5a76598a4a4526052a7917691a96176514051a021502182a642a674957195a465a265a1652165956461546152
private theorem box36647_13_gram264_checked : box36647_13_gram264.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram263_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram264_run (by decide +kernel)

private def box36647_13_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram263_right.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742704272a5a765749276914051804182a981a992a6927672a5a765986471547492a7917691a9615061405172a586a4915471546052a791a96176517451a021502182a642a6927674957195a465a265a16571652165956461546152))).map Grid.toRows)
private def box36647_13_gram265_run0 : Option (Grid 11) := box36647_13_gram265_run0Rows.map Grid.ofRows
private theorem box36647_13_gram265_run0_eq : (box36647_13_gram263_right.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742704272a5a765749276914051804182a981a992a6927672a5a765986471547492a7917691a9615061405172a586a4915471546052a791a96176517451a021502182a642a6927674957195a465a265a16571652165956461546152)) = box36647_13_gram265_run0 := by decide +kernel

private def box36647_13_gram265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram265_run0.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742704272a5a765749276914051804182a981a992a6927672a5a765986471547492a7917691a9615061405172a586a4915471546052a791a96176517451a021502182a642a6927674957195))).map Grid.toRows)
private def box36647_13_gram265_run8 : Option (Grid 11) := box36647_13_gram265_run8Rows.map Grid.ofRows
private theorem box36647_13_gram265_run8_eq : (box36647_13_gram265_run0.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742704272a5a765749276914051804182a981a992a6927672a5a765986471547492a7917691a9615061405172a586a4915471546052a791a96176517451a021502182a642a6927674957195)) = box36647_13_gram265_run8 := by decide +kernel

private def box36647_13_gram265_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram265_run8.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742704272a5a765749276914051804182a981a992a6927672a5a765986471547492a7917691a9615061405172a586a4915471546052a791a9617651))).map Grid.toRows)
private def box36647_13_gram265_run16 : Option (Grid 11) := box36647_13_gram265_run16Rows.map Grid.ofRows
private theorem box36647_13_gram265_run16_eq : (box36647_13_gram265_run8.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742704272a5a765749276914051804182a981a992a6927672a5a765986471547492a7917691a9615061405172a586a4915471546052a791a9617651)) = box36647_13_gram265_run16 := by decide +kernel

private def box36647_13_gram265_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram265_run16.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742704272a5a765749276914051804182a981a992a6927672a5a765986471547492a7917691a96150614051))).map Grid.toRows)
private def box36647_13_gram265_run24 : Option (Grid 11) := box36647_13_gram265_run24Rows.map Grid.ofRows
private theorem box36647_13_gram265_run24_eq : (box36647_13_gram265_run16.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742704272a5a765749276914051804182a981a992a6927672a5a765986471547492a7917691a96150614051)) = box36647_13_gram265_run24 := by decide +kernel

private def box36647_13_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram265_run24.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742704272a5a765749276914051804182a981a992a6927672a5a765))).map Grid.toRows)
private def box36647_13_gram265_run32 : Option (Grid 11) := box36647_13_gram265_run32Rows.map Grid.ofRows
private theorem box36647_13_gram265_run32_eq : (box36647_13_gram265_run24.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742704272a5a765749276914051804182a981a992a6927672a5a765)) = box36647_13_gram265_run32 := by decide +kernel

private def box36647_13_gram265_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram265_run32.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742704272a5a76574927691))).map Grid.toRows)
private def box36647_13_gram265_run40 : Option (Grid 11) := box36647_13_gram265_run40Rows.map Grid.ofRows
private theorem box36647_13_gram265_run40_eq : (box36647_13_gram265_run32.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742704272a5a76574927691)) = box36647_13_gram265_run40 := by decide +kernel

private def box36647_13_gram265_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram265_run40.bind (run row36647Orientation.signs 3 0x742040a8a084))).map Grid.toRows)
private def box36647_13_gram265_run48 : Option (Grid 11) := box36647_13_gram265_run48Rows.map Grid.ofRows
private theorem box36647_13_gram265_run48_eq : (box36647_13_gram265_run40.bind (run row36647Orientation.signs 3 0x742040a8a084)) = box36647_13_gram265_run48 := by decide +kernel

private theorem box36647_13_gram265_run : box36647_13_gram263_right.bind (run row36647Orientation.signs 51 0x742040a8a084708380738742704272a5a765749276914051804182a981a992a6927672a5a765986471547492a7917691a9615061405172a586a4915471546052a791a96176517451a021502182a642a6927674957195a465a265a16571652165956461546152) = box36647_13_gram265_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x742040a8a084708380738742704272a5a765749276914051804182a981a992a6927672a5a765986471547492a7917691a9615061405172a586a4915471546052a791a96176517451a021502182a642a6927674957195a465a265a16571652165956461546152 box36647_13_gram265_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x742040a8a084708380738742704272a5a765749276914051804182a981a992a6927672a5a765986471547492a7917691a9615061405172a586a4915471546052a791a96176517451a021502182a642a6927674957195 box36647_13_gram265_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x742040a8a084708380738742704272a5a765749276914051804182a981a992a6927672a5a765986471547492a7917691a9615061405172a586a4915471546052a791a9617651 box36647_13_gram265_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x742040a8a084708380738742704272a5a765749276914051804182a981a992a6927672a5a765986471547492a7917691a96150614051 box36647_13_gram265_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x742040a8a084708380738742704272a5a765749276914051804182a981a992a6927672a5a765 box36647_13_gram265_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x742040a8a084708380738742704272a5a76574927691 box36647_13_gram265_run40_eq (box36647_13_gram265_run48_eq))))))

def box36647_13_gram265 : Tree 11 := .close 51 0x742040a8a084708380738742704272a5a765749276914051804182a981a992a6927672a5a765986471547492a7917691a9615061405172a586a4915471546052a791a96176517451a021502182a642a6927674957195a465a265a16571652165956461546152
private theorem box36647_13_gram265_checked : box36647_13_gram265.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram263_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram265_run (by decide +kernel)

def box36647_13_gram263 : Tree 11 := .split 3 0x915495648654 5 6 (95024492582794) box36647_13_gram264 box36647_13_gram265
private theorem box36647_13_gram263_checked : box36647_13_gram263.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram262_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram263_run box36647_13_gram263_left_eq box36647_13_gram263_right_eq box36647_13_gram264_checked box36647_13_gram265_checked

private def box36647_13_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram262_right.bind (run row36647Orientation.signs 3 0x654242a6a465))).map Grid.toRows)
private def box36647_13_gram266_run0 : Option (Grid 11) := box36647_13_gram266_run0Rows.map Grid.ofRows
private theorem box36647_13_gram266_run0_eq : (box36647_13_gram262_right.bind (run row36647Orientation.signs 3 0x654242a6a465)) = box36647_13_gram266_run0 := by decide +kernel

private theorem box36647_13_gram266_run : box36647_13_gram262_right.bind (run row36647Orientation.signs 3 0x654242a6a465) = box36647_13_gram266_run0 :=
  box36647_13_gram266_run0_eq

def box36647_13_gram266 : Tree 11 := .close 3 0x654242a6a465
private theorem box36647_13_gram266_checked : box36647_13_gram266.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram262_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram266_run (by decide +kernel)

def box36647_13_gram262 : Tree 11 := .split 1 0xa265 4 6 (-187858038704700) box36647_13_gram263 box36647_13_gram266
private theorem box36647_13_gram262_checked : box36647_13_gram262.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram256_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram262_run box36647_13_gram262_left_eq box36647_13_gram262_right_eq box36647_13_gram263_checked box36647_13_gram266_checked

def box36647_13_gram256 : Tree 11 := .split 12 0xa0525042425150212154425121a66194915442a6a4659564 5 6 (88835589508000) box36647_13_gram257 box36647_13_gram262
private theorem box36647_13_gram256_checked : box36647_13_gram256.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram255_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram256_run box36647_13_gram256_left_eq box36647_13_gram256_right_eq box36647_13_gram257_checked box36647_13_gram262_checked

private theorem box36647_13_gram267_run : box36647_13_gram255_right.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram255_right :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram255_right

private def box36647_13_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram255_right 0 0 5 6 (88835589508000) false).map Grid.toRows)
private def box36647_13_gram267_left : Option (Grid 11) := box36647_13_gram267_leftRows.map Grid.ofRows
private theorem box36647_13_gram267_left_eq : splitChild? row36647Orientation.signs box36647_13_gram255_right 0 0 5 6 (88835589508000) false = box36647_13_gram267_left := by decide +kernel

private def box36647_13_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram255_right 0 0 5 6 (88835589508000) true).map Grid.toRows)
private def box36647_13_gram267_right : Option (Grid 11) := box36647_13_gram267_rightRows.map Grid.ofRows
private theorem box36647_13_gram267_right_eq : splitChild? row36647Orientation.signs box36647_13_gram255_right 0 0 5 6 (88835589508000) true = box36647_13_gram267_right := by decide +kernel

private def box36647_13_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram267_left.bind (run row36647Orientation.signs 8 0x71656152425121a661949154a2659564))).map Grid.toRows)
private def box36647_13_gram268_run0 : Option (Grid 11) := box36647_13_gram268_run0Rows.map Grid.ofRows
private theorem box36647_13_gram268_run0_eq : (box36647_13_gram267_left.bind (run row36647Orientation.signs 8 0x71656152425121a661949154a2659564)) = box36647_13_gram268_run0 := by decide +kernel

private theorem box36647_13_gram268_run : box36647_13_gram267_left.bind (run row36647Orientation.signs 8 0x71656152425121a661949154a2659564) = box36647_13_gram268_run0 :=
  box36647_13_gram268_run0_eq

private def box36647_13_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram268_run0 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram268_left : Option (Grid 11) := box36647_13_gram268_leftRows.map Grid.ofRows
private theorem box36647_13_gram268_left_eq : splitChild? row36647Orientation.signs box36647_13_gram268_run0 0 0 4 6 (-187858038704700) false = box36647_13_gram268_left := by decide +kernel

private def box36647_13_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram268_run0 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram268_right : Option (Grid 11) := box36647_13_gram268_rightRows.map Grid.ofRows
private theorem box36647_13_gram268_right_eq : splitChild? row36647Orientation.signs box36647_13_gram268_run0 0 0 4 6 (-187858038704700) true = box36647_13_gram268_right := by decide +kernel

private def box36647_13_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram268_left.bind (run row36647Orientation.signs 2 0x82a69564))).map Grid.toRows)
private def box36647_13_gram269_run0 : Option (Grid 11) := box36647_13_gram269_run0Rows.map Grid.ofRows
private theorem box36647_13_gram269_run0_eq : (box36647_13_gram268_left.bind (run row36647Orientation.signs 2 0x82a69564)) = box36647_13_gram269_run0 := by decide +kernel

private theorem box36647_13_gram269_run : box36647_13_gram268_left.bind (run row36647Orientation.signs 2 0x82a69564) = box36647_13_gram269_run0 :=
  box36647_13_gram269_run0_eq

private def box36647_13_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram269_run0 0 0 4 5 (95024492582794) false).map Grid.toRows)
private def box36647_13_gram269_left : Option (Grid 11) := box36647_13_gram269_leftRows.map Grid.ofRows
private theorem box36647_13_gram269_left_eq : splitChild? row36647Orientation.signs box36647_13_gram269_run0 0 0 4 5 (95024492582794) false = box36647_13_gram269_left := by decide +kernel

private def box36647_13_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram269_run0 0 0 4 5 (95024492582794) true).map Grid.toRows)
private def box36647_13_gram269_right : Option (Grid 11) := box36647_13_gram269_rightRows.map Grid.ofRows
private theorem box36647_13_gram269_right_eq : splitChild? row36647Orientation.signs box36647_13_gram269_run0 0 0 4 5 (95024492582794) true = box36647_13_gram269_right := by decide +kernel

private def box36647_13_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram269_left.bind (run row36647Orientation.signs 8 0x40a8a084807387427061746571656072769171657083874276914051804181a972a571659154a0525042a7917691a96176514051502142a674957195a465a16521659864956486548254915461544251))).map Grid.toRows)
private def box36647_13_gram270_run0 : Option (Grid 11) := box36647_13_gram270_run0Rows.map Grid.ofRows
private theorem box36647_13_gram270_run0_eq : (box36647_13_gram269_left.bind (run row36647Orientation.signs 8 0x40a8a084807387427061746571656072769171657083874276914051804181a972a571659154a0525042a7917691a96176514051502142a674957195a465a16521659864956486548254915461544251)) = box36647_13_gram270_run0 := by decide +kernel

private def box36647_13_gram270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram270_run0.bind (run row36647Orientation.signs 8 0x40a8a084807387427061746571656072769171657083874276914051804181a972a571659154a0525042a7917691a96176514051502142a674957195a465a165))).map Grid.toRows)
private def box36647_13_gram270_run8 : Option (Grid 11) := box36647_13_gram270_run8Rows.map Grid.ofRows
private theorem box36647_13_gram270_run8_eq : (box36647_13_gram270_run0.bind (run row36647Orientation.signs 8 0x40a8a084807387427061746571656072769171657083874276914051804181a972a571659154a0525042a7917691a96176514051502142a674957195a465a165)) = box36647_13_gram270_run8 := by decide +kernel

private def box36647_13_gram270_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram270_run8.bind (run row36647Orientation.signs 8 0x40a8a084807387427061746571656072769171657083874276914051804181a972a571659154a0525042a7917691a961))).map Grid.toRows)
private def box36647_13_gram270_run16 : Option (Grid 11) := box36647_13_gram270_run16Rows.map Grid.ofRows
private theorem box36647_13_gram270_run16_eq : (box36647_13_gram270_run8.bind (run row36647Orientation.signs 8 0x40a8a084807387427061746571656072769171657083874276914051804181a972a571659154a0525042a7917691a961)) = box36647_13_gram270_run16 := by decide +kernel

private def box36647_13_gram270_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram270_run16.bind (run row36647Orientation.signs 8 0x40a8a084807387427061746571656072769171657083874276914051804181a9))).map Grid.toRows)
private def box36647_13_gram270_run24 : Option (Grid 11) := box36647_13_gram270_run24Rows.map Grid.ofRows
private theorem box36647_13_gram270_run24_eq : (box36647_13_gram270_run16.bind (run row36647Orientation.signs 8 0x40a8a084807387427061746571656072769171657083874276914051804181a9)) = box36647_13_gram270_run24 := by decide +kernel

private def box36647_13_gram270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram270_run24.bind (run row36647Orientation.signs 8 0x40a8a084807387427061746571656072))).map Grid.toRows)
private def box36647_13_gram270_run32 : Option (Grid 11) := box36647_13_gram270_run32Rows.map Grid.ofRows
private theorem box36647_13_gram270_run32_eq : (box36647_13_gram270_run24.bind (run row36647Orientation.signs 8 0x40a8a084807387427061746571656072)) = box36647_13_gram270_run32 := by decide +kernel

private theorem box36647_13_gram270_run : box36647_13_gram269_left.bind (run row36647Orientation.signs 40 0x40a8a084807387427061746571656072769171657083874276914051804181a972a571659154a0525042a7917691a96176514051502142a674957195a465a16521659864956486548254915461544251) = box36647_13_gram270_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x40a8a084807387427061746571656072769171657083874276914051804181a972a571659154a0525042a7917691a96176514051502142a674957195a465a16521659864956486548254915461544251 box36647_13_gram270_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x40a8a084807387427061746571656072769171657083874276914051804181a972a571659154a0525042a7917691a96176514051502142a674957195a465a165 box36647_13_gram270_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x40a8a084807387427061746571656072769171657083874276914051804181a972a571659154a0525042a7917691a961 box36647_13_gram270_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x40a8a084807387427061746571656072769171657083874276914051804181a9 box36647_13_gram270_run24_eq (box36647_13_gram270_run32_eq))))

def box36647_13_gram270 : Tree 11 := .close 40 0x40a8a084807387427061746571656072769171657083874276914051804181a972a571659154a0525042a7917691a96176514051502142a674957195a465a16521659864956486548254915461544251
private theorem box36647_13_gram270_checked : box36647_13_gram270.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram269_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram270_run (by decide +kernel)

private def box36647_13_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram269_right.bind (run row36647Orientation.signs 8 0x21303176716563843284827343826372437287427691324082a943a87465716598647691a361312092a6716563727691a9614051327072a57165706586a4915460525042a7917691a96176514051502142a674957195a465a1652165956486548254915461544251))).map Grid.toRows)
private def box36647_13_gram271_run0 : Option (Grid 11) := box36647_13_gram271_run0Rows.map Grid.ofRows
private theorem box36647_13_gram271_run0_eq : (box36647_13_gram269_right.bind (run row36647Orientation.signs 8 0x21303176716563843284827343826372437287427691324082a943a87465716598647691a361312092a6716563727691a9614051327072a57165706586a4915460525042a7917691a96176514051502142a674957195a465a1652165956486548254915461544251)) = box36647_13_gram271_run0 := by decide +kernel

private def box36647_13_gram271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram271_run0.bind (run row36647Orientation.signs 8 0x21303176716563843284827343826372437287427691324082a943a87465716598647691a361312092a6716563727691a9614051327072a57165706586a4915460525042a7917691a96176514051502142a674957195a465))).map Grid.toRows)
private def box36647_13_gram271_run8 : Option (Grid 11) := box36647_13_gram271_run8Rows.map Grid.ofRows
private theorem box36647_13_gram271_run8_eq : (box36647_13_gram271_run0.bind (run row36647Orientation.signs 8 0x21303176716563843284827343826372437287427691324082a943a87465716598647691a361312092a6716563727691a9614051327072a57165706586a4915460525042a7917691a96176514051502142a674957195a465)) = box36647_13_gram271_run8 := by decide +kernel

private def box36647_13_gram271_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram271_run8.bind (run row36647Orientation.signs 8 0x21303176716563843284827343826372437287427691324082a943a87465716598647691a361312092a6716563727691a9614051327072a57165706586a4915460525042a7917691))).map Grid.toRows)
private def box36647_13_gram271_run16 : Option (Grid 11) := box36647_13_gram271_run16Rows.map Grid.ofRows
private theorem box36647_13_gram271_run16_eq : (box36647_13_gram271_run8.bind (run row36647Orientation.signs 8 0x21303176716563843284827343826372437287427691324082a943a87465716598647691a361312092a6716563727691a9614051327072a57165706586a4915460525042a7917691)) = box36647_13_gram271_run16 := by decide +kernel

private def box36647_13_gram271_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram271_run16.bind (run row36647Orientation.signs 8 0x21303176716563843284827343826372437287427691324082a943a87465716598647691a361312092a6716563727691a9614051327072a5))).map Grid.toRows)
private def box36647_13_gram271_run24 : Option (Grid 11) := box36647_13_gram271_run24Rows.map Grid.ofRows
private theorem box36647_13_gram271_run24_eq : (box36647_13_gram271_run16.bind (run row36647Orientation.signs 8 0x21303176716563843284827343826372437287427691324082a943a87465716598647691a361312092a6716563727691a9614051327072a5)) = box36647_13_gram271_run24 := by decide +kernel

private def box36647_13_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram271_run24.bind (run row36647Orientation.signs 8 0x21303176716563843284827343826372437287427691324082a943a87465716598647691a3613120))).map Grid.toRows)
private def box36647_13_gram271_run32 : Option (Grid 11) := box36647_13_gram271_run32Rows.map Grid.ofRows
private theorem box36647_13_gram271_run32_eq : (box36647_13_gram271_run24.bind (run row36647Orientation.signs 8 0x21303176716563843284827343826372437287427691324082a943a87465716598647691a3613120)) = box36647_13_gram271_run32 := by decide +kernel

private def box36647_13_gram271_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram271_run32.bind (run row36647Orientation.signs 8 0x213031767165638432848273438263724372874276913240))).map Grid.toRows)
private def box36647_13_gram271_run40 : Option (Grid 11) := box36647_13_gram271_run40Rows.map Grid.ofRows
private theorem box36647_13_gram271_run40_eq : (box36647_13_gram271_run32.bind (run row36647Orientation.signs 8 0x213031767165638432848273438263724372874276913240)) = box36647_13_gram271_run40 := by decide +kernel

private def box36647_13_gram271_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram271_run40.bind (run row36647Orientation.signs 4 0x2130317671656384))).map Grid.toRows)
private def box36647_13_gram271_run48 : Option (Grid 11) := box36647_13_gram271_run48Rows.map Grid.ofRows
private theorem box36647_13_gram271_run48_eq : (box36647_13_gram271_run40.bind (run row36647Orientation.signs 4 0x2130317671656384)) = box36647_13_gram271_run48 := by decide +kernel

private theorem box36647_13_gram271_run : box36647_13_gram269_right.bind (run row36647Orientation.signs 52 0x21303176716563843284827343826372437287427691324082a943a87465716598647691a361312092a6716563727691a9614051327072a57165706586a4915460525042a7917691a96176514051502142a674957195a465a1652165956486548254915461544251) = box36647_13_gram271_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x21303176716563843284827343826372437287427691324082a943a87465716598647691a361312092a6716563727691a9614051327072a57165706586a4915460525042a7917691a96176514051502142a674957195a465a1652165956486548254915461544251 box36647_13_gram271_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x21303176716563843284827343826372437287427691324082a943a87465716598647691a361312092a6716563727691a9614051327072a57165706586a4915460525042a7917691a96176514051502142a674957195a465 box36647_13_gram271_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x21303176716563843284827343826372437287427691324082a943a87465716598647691a361312092a6716563727691a9614051327072a57165706586a4915460525042a7917691 box36647_13_gram271_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x21303176716563843284827343826372437287427691324082a943a87465716598647691a361312092a6716563727691a9614051327072a5 box36647_13_gram271_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x21303176716563843284827343826372437287427691324082a943a87465716598647691a3613120 box36647_13_gram271_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x213031767165638432848273438263724372874276913240 box36647_13_gram271_run40_eq (box36647_13_gram271_run48_eq))))))

def box36647_13_gram271 : Tree 11 := .close 52 0x21303176716563843284827343826372437287427691324082a943a87465716598647691a361312092a6716563727691a9614051327072a57165706586a4915460525042a7917691a96176514051502142a674957195a465a1652165956486548254915461544251
private theorem box36647_13_gram271_checked : box36647_13_gram271.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram269_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram271_run (by decide +kernel)

def box36647_13_gram269 : Tree 11 := .split 2 0x82a69564 4 5 (95024492582794) box36647_13_gram270 box36647_13_gram271
private theorem box36647_13_gram269_checked : box36647_13_gram269.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram268_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram269_run box36647_13_gram269_left_eq box36647_13_gram269_right_eq box36647_13_gram270_checked box36647_13_gram271_checked

private def box36647_13_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram268_right.bind (run row36647Orientation.signs 3 0x654242a6a465))).map Grid.toRows)
private def box36647_13_gram272_run0 : Option (Grid 11) := box36647_13_gram272_run0Rows.map Grid.ofRows
private theorem box36647_13_gram272_run0_eq : (box36647_13_gram268_right.bind (run row36647Orientation.signs 3 0x654242a6a465)) = box36647_13_gram272_run0 := by decide +kernel

private theorem box36647_13_gram272_run : box36647_13_gram268_right.bind (run row36647Orientation.signs 3 0x654242a6a465) = box36647_13_gram272_run0 :=
  box36647_13_gram272_run0_eq

def box36647_13_gram272 : Tree 11 := .close 3 0x654242a6a465
private theorem box36647_13_gram272_checked : box36647_13_gram272.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram268_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram272_run (by decide +kernel)

def box36647_13_gram268 : Tree 11 := .split 8 0x71656152425121a661949154a2659564 4 6 (-187858038704700) box36647_13_gram269 box36647_13_gram272
private theorem box36647_13_gram268_checked : box36647_13_gram268.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram267_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram268_run box36647_13_gram268_left_eq box36647_13_gram268_right_eq box36647_13_gram269_checked box36647_13_gram272_checked

private def box36647_13_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram267_right.bind (run row36647Orientation.signs 8 0xa9618254615242512154425121a9a964915482a642a69276a465a2659564))).map Grid.toRows)
private def box36647_13_gram273_run0 : Option (Grid 11) := box36647_13_gram273_run0Rows.map Grid.ofRows
private theorem box36647_13_gram273_run0_eq : (box36647_13_gram267_right.bind (run row36647Orientation.signs 8 0xa9618254615242512154425121a9a964915482a642a69276a465a2659564)) = box36647_13_gram273_run0 := by decide +kernel

private def box36647_13_gram273_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram273_run0.bind (run row36647Orientation.signs 7 0xa9618254615242512154425121a9))).map Grid.toRows)
private def box36647_13_gram273_run8 : Option (Grid 11) := box36647_13_gram273_run8Rows.map Grid.ofRows
private theorem box36647_13_gram273_run8_eq : (box36647_13_gram273_run0.bind (run row36647Orientation.signs 7 0xa9618254615242512154425121a9)) = box36647_13_gram273_run8 := by decide +kernel

private theorem box36647_13_gram273_run : box36647_13_gram267_right.bind (run row36647Orientation.signs 15 0xa9618254615242512154425121a9a964915482a642a69276a465a2659564) = box36647_13_gram273_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0xa9618254615242512154425121a9a964915482a642a69276a465a2659564 box36647_13_gram273_run0_eq (box36647_13_gram273_run8_eq)

private def box36647_13_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram273_run8 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram273_left : Option (Grid 11) := box36647_13_gram273_leftRows.map Grid.ofRows
private theorem box36647_13_gram273_left_eq : splitChild? row36647Orientation.signs box36647_13_gram273_run8 0 0 4 6 (-187858038704700) false = box36647_13_gram273_left := by decide +kernel

private def box36647_13_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram273_run8 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram273_right : Option (Grid 11) := box36647_13_gram273_rightRows.map Grid.ofRows
private theorem box36647_13_gram273_right_eq : splitChild? row36647Orientation.signs box36647_13_gram273_run8 0 0 4 6 (-187858038704700) true = box36647_13_gram273_right := by decide +kernel

private def box36647_13_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram273_left.bind (run row36647Orientation.signs 8 0x86a9a961a16561546184915481a97465986495648654))).map Grid.toRows)
private def box36647_13_gram274_run0 : Option (Grid 11) := box36647_13_gram274_run0Rows.map Grid.ofRows
private theorem box36647_13_gram274_run0_eq : (box36647_13_gram273_left.bind (run row36647Orientation.signs 8 0x86a9a961a16561546184915481a97465986495648654)) = box36647_13_gram274_run0 := by decide +kernel

private def box36647_13_gram274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram274_run0.bind (run row36647Orientation.signs 3 0x86a9a961a165))).map Grid.toRows)
private def box36647_13_gram274_run8 : Option (Grid 11) := box36647_13_gram274_run8Rows.map Grid.ofRows
private theorem box36647_13_gram274_run8_eq : (box36647_13_gram274_run0.bind (run row36647Orientation.signs 3 0x86a9a961a165)) = box36647_13_gram274_run8 := by decide +kernel

private theorem box36647_13_gram274_run : box36647_13_gram273_left.bind (run row36647Orientation.signs 11 0x86a9a961a16561546184915481a97465986495648654) = box36647_13_gram274_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x86a9a961a16561546184915481a97465986495648654 box36647_13_gram274_run0_eq (box36647_13_gram274_run8_eq)

private def box36647_13_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram274_run8 0 0 4 5 (95024492582794) false).map Grid.toRows)
private def box36647_13_gram274_left : Option (Grid 11) := box36647_13_gram274_leftRows.map Grid.ofRows
private theorem box36647_13_gram274_left_eq : splitChild? row36647Orientation.signs box36647_13_gram274_run8 0 0 4 5 (95024492582794) false = box36647_13_gram274_left := by decide +kernel

private def box36647_13_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram274_run8 0 0 4 5 (95024492582794) true).map Grid.toRows)
private def box36647_13_gram274_right : Option (Grid 11) := box36647_13_gram274_rightRows.map Grid.ofRows
private theorem box36647_13_gram274_right_eq : splitChild? row36647Orientation.signs box36647_13_gram274_run8 0 0 4 5 (95024492582794) true = box36647_13_gram274_right := by decide +kernel

private def box36647_13_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram274_left.bind (run row36647Orientation.signs 8 0x10766075769450747154708374928072874287327061745132407120821082a943a89276986470838073749287427691a36170614051804186a982a981a992769864715474926372605250427691a9614051502186a9927672a5a76598649254915471542154a7917691a9617651312086a942a674957195a465a1659864956486548254915461544251))).map Grid.toRows)
private def box36647_13_gram275_run0 : Option (Grid 11) := box36647_13_gram275_run0Rows.map Grid.ofRows
private theorem box36647_13_gram275_run0_eq : (box36647_13_gram274_left.bind (run row36647Orientation.signs 8 0x10766075769450747154708374928072874287327061745132407120821082a943a89276986470838073749287427691a36170614051804186a982a981a992769864715474926372605250427691a9614051502186a9927672a5a76598649254915471542154a7917691a9617651312086a942a674957195a465a1659864956486548254915461544251)) = box36647_13_gram275_run0 := by decide +kernel

private def box36647_13_gram275_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram275_run0.bind (run row36647Orientation.signs 8 0x10766075769450747154708374928072874287327061745132407120821082a943a89276986470838073749287427691a36170614051804186a982a981a992769864715474926372605250427691a9614051502186a9927672a5a76598649254915471542154a7917691a9617651312086a942a674957195a465))).map Grid.toRows)
private def box36647_13_gram275_run8 : Option (Grid 11) := box36647_13_gram275_run8Rows.map Grid.ofRows
private theorem box36647_13_gram275_run8_eq : (box36647_13_gram275_run0.bind (run row36647Orientation.signs 8 0x10766075769450747154708374928072874287327061745132407120821082a943a89276986470838073749287427691a36170614051804186a982a981a992769864715474926372605250427691a9614051502186a9927672a5a76598649254915471542154a7917691a9617651312086a942a674957195a465)) = box36647_13_gram275_run8 := by decide +kernel

private def box36647_13_gram275_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram275_run8.bind (run row36647Orientation.signs 8 0x10766075769450747154708374928072874287327061745132407120821082a943a89276986470838073749287427691a36170614051804186a982a981a992769864715474926372605250427691a9614051502186a9927672a5a76598649254915471542154a7917691))).map Grid.toRows)
private def box36647_13_gram275_run16 : Option (Grid 11) := box36647_13_gram275_run16Rows.map Grid.ofRows
private theorem box36647_13_gram275_run16_eq : (box36647_13_gram275_run8.bind (run row36647Orientation.signs 8 0x10766075769450747154708374928072874287327061745132407120821082a943a89276986470838073749287427691a36170614051804186a982a981a992769864715474926372605250427691a9614051502186a9927672a5a76598649254915471542154a7917691)) = box36647_13_gram275_run16 := by decide +kernel

private def box36647_13_gram275_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram275_run16.bind (run row36647Orientation.signs 8 0x10766075769450747154708374928072874287327061745132407120821082a943a89276986470838073749287427691a36170614051804186a982a981a992769864715474926372605250427691a9614051502186a9927672a5))).map Grid.toRows)
private def box36647_13_gram275_run24 : Option (Grid 11) := box36647_13_gram275_run24Rows.map Grid.ofRows
private theorem box36647_13_gram275_run24_eq : (box36647_13_gram275_run16.bind (run row36647Orientation.signs 8 0x10766075769450747154708374928072874287327061745132407120821082a943a89276986470838073749287427691a36170614051804186a982a981a992769864715474926372605250427691a9614051502186a9927672a5)) = box36647_13_gram275_run24 := by decide +kernel

private def box36647_13_gram275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram275_run24.bind (run row36647Orientation.signs 8 0x10766075769450747154708374928072874287327061745132407120821082a943a89276986470838073749287427691a36170614051804186a982a981a9927698647154749263726052))).map Grid.toRows)
private def box36647_13_gram275_run32 : Option (Grid 11) := box36647_13_gram275_run32Rows.map Grid.ofRows
private theorem box36647_13_gram275_run32_eq : (box36647_13_gram275_run24.bind (run row36647Orientation.signs 8 0x10766075769450747154708374928072874287327061745132407120821082a943a89276986470838073749287427691a36170614051804186a982a981a9927698647154749263726052)) = box36647_13_gram275_run32 := by decide +kernel

private def box36647_13_gram275_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram275_run32.bind (run row36647Orientation.signs 8 0x10766075769450747154708374928072874287327061745132407120821082a943a89276986470838073749287427691a36170614051804186a9))).map Grid.toRows)
private def box36647_13_gram275_run40 : Option (Grid 11) := box36647_13_gram275_run40Rows.map Grid.ofRows
private theorem box36647_13_gram275_run40_eq : (box36647_13_gram275_run32.bind (run row36647Orientation.signs 8 0x10766075769450747154708374928072874287327061745132407120821082a943a89276986470838073749287427691a36170614051804186a9)) = box36647_13_gram275_run40 := by decide +kernel

private def box36647_13_gram275_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram275_run40.bind (run row36647Orientation.signs 8 0x10766075769450747154708374928072874287327061745132407120821082a943a89276986470838073))).map Grid.toRows)
private def box36647_13_gram275_run48 : Option (Grid 11) := box36647_13_gram275_run48Rows.map Grid.ofRows
private theorem box36647_13_gram275_run48_eq : (box36647_13_gram275_run40.bind (run row36647Orientation.signs 8 0x10766075769450747154708374928072874287327061745132407120821082a943a89276986470838073)) = box36647_13_gram275_run48 := by decide +kernel

private def box36647_13_gram275_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram275_run48.bind (run row36647Orientation.signs 8 0x1076607576945074715470837492807287428732706174513240))).map Grid.toRows)
private def box36647_13_gram275_run56 : Option (Grid 11) := box36647_13_gram275_run56Rows.map Grid.ofRows
private theorem box36647_13_gram275_run56_eq : (box36647_13_gram275_run48.bind (run row36647Orientation.signs 8 0x1076607576945074715470837492807287428732706174513240)) = box36647_13_gram275_run56 := by decide +kernel

private def box36647_13_gram275_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram275_run56.bind (run row36647Orientation.signs 5 0x10766075769450747154))).map Grid.toRows)
private def box36647_13_gram275_run64 : Option (Grid 11) := box36647_13_gram275_run64Rows.map Grid.ofRows
private theorem box36647_13_gram275_run64_eq : (box36647_13_gram275_run56.bind (run row36647Orientation.signs 5 0x10766075769450747154)) = box36647_13_gram275_run64 := by decide +kernel

private theorem box36647_13_gram275_run : box36647_13_gram274_left.bind (run row36647Orientation.signs 69 0x10766075769450747154708374928072874287327061745132407120821082a943a89276986470838073749287427691a36170614051804186a982a981a992769864715474926372605250427691a9614051502186a9927672a5a76598649254915471542154a7917691a9617651312086a942a674957195a465a1659864956486548254915461544251) = box36647_13_gram275_run64 :=
  run_from_eq row36647Orientation.signs 8 61 0x10766075769450747154708374928072874287327061745132407120821082a943a89276986470838073749287427691a36170614051804186a982a981a992769864715474926372605250427691a9614051502186a9927672a5a76598649254915471542154a7917691a9617651312086a942a674957195a465a1659864956486548254915461544251 box36647_13_gram275_run0_eq (run_from_eq row36647Orientation.signs 8 53 0x10766075769450747154708374928072874287327061745132407120821082a943a89276986470838073749287427691a36170614051804186a982a981a992769864715474926372605250427691a9614051502186a9927672a5a76598649254915471542154a7917691a9617651312086a942a674957195a465 box36647_13_gram275_run8_eq (run_from_eq row36647Orientation.signs 8 45 0x10766075769450747154708374928072874287327061745132407120821082a943a89276986470838073749287427691a36170614051804186a982a981a992769864715474926372605250427691a9614051502186a9927672a5a76598649254915471542154a7917691 box36647_13_gram275_run16_eq (run_from_eq row36647Orientation.signs 8 37 0x10766075769450747154708374928072874287327061745132407120821082a943a89276986470838073749287427691a36170614051804186a982a981a992769864715474926372605250427691a9614051502186a9927672a5 box36647_13_gram275_run24_eq (run_from_eq row36647Orientation.signs 8 29 0x10766075769450747154708374928072874287327061745132407120821082a943a89276986470838073749287427691a36170614051804186a982a981a9927698647154749263726052 box36647_13_gram275_run32_eq (run_from_eq row36647Orientation.signs 8 21 0x10766075769450747154708374928072874287327061745132407120821082a943a89276986470838073749287427691a36170614051804186a9 box36647_13_gram275_run40_eq (run_from_eq row36647Orientation.signs 8 13 0x10766075769450747154708374928072874287327061745132407120821082a943a89276986470838073 box36647_13_gram275_run48_eq (run_from_eq row36647Orientation.signs 8 5 0x1076607576945074715470837492807287428732706174513240 box36647_13_gram275_run56_eq (box36647_13_gram275_run64_eq))))))))

def box36647_13_gram275 : Tree 11 := .close 69 0x10766075769450747154708374928072874287327061745132407120821082a943a89276986470838073749287427691a36170614051804186a982a981a992769864715474926372605250427691a9614051502186a9927672a5a76598649254915471542154a7917691a9617651312086a942a674957195a465a1659864956486548254915461544251
private theorem box36647_13_gram275_checked : box36647_13_gram275.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram274_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram275_run (by decide +kernel)

private def box36647_13_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram274_right.bind (run row36647Orientation.signs 8 0x32103287318482734372874287323240312074924382327082a943a8927672a5986470838742a342a79176917061804186a981a97154749243727496927672a5a7917691a96140517195769498649154605250424051502142a6a4657465a165216595648654825461544251))).map Grid.toRows)
private def box36647_13_gram276_run0 : Option (Grid 11) := box36647_13_gram276_run0Rows.map Grid.ofRows
private theorem box36647_13_gram276_run0_eq : (box36647_13_gram274_right.bind (run row36647Orientation.signs 8 0x32103287318482734372874287323240312074924382327082a943a8927672a5986470838742a342a79176917061804186a981a97154749243727496927672a5a7917691a96140517195769498649154605250424051502142a6a4657465a165216595648654825461544251)) = box36647_13_gram276_run0 := by decide +kernel

private def box36647_13_gram276_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram276_run0.bind (run row36647Orientation.signs 8 0x32103287318482734372874287323240312074924382327082a943a8927672a5986470838742a342a79176917061804186a981a97154749243727496927672a5a7917691a96140517195769498649154605250424051502142a6a465))).map Grid.toRows)
private def box36647_13_gram276_run8 : Option (Grid 11) := box36647_13_gram276_run8Rows.map Grid.ofRows
private theorem box36647_13_gram276_run8_eq : (box36647_13_gram276_run0.bind (run row36647Orientation.signs 8 0x32103287318482734372874287323240312074924382327082a943a8927672a5986470838742a342a79176917061804186a981a97154749243727496927672a5a7917691a96140517195769498649154605250424051502142a6a465)) = box36647_13_gram276_run8 := by decide +kernel

private def box36647_13_gram276_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram276_run8.bind (run row36647Orientation.signs 8 0x32103287318482734372874287323240312074924382327082a943a8927672a5986470838742a342a79176917061804186a981a97154749243727496927672a5a7917691a961405171957694))).map Grid.toRows)
private def box36647_13_gram276_run16 : Option (Grid 11) := box36647_13_gram276_run16Rows.map Grid.ofRows
private theorem box36647_13_gram276_run16_eq : (box36647_13_gram276_run8.bind (run row36647Orientation.signs 8 0x32103287318482734372874287323240312074924382327082a943a8927672a5986470838742a342a79176917061804186a981a97154749243727496927672a5a7917691a961405171957694)) = box36647_13_gram276_run16 := by decide +kernel

private def box36647_13_gram276_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram276_run16.bind (run row36647Orientation.signs 8 0x32103287318482734372874287323240312074924382327082a943a8927672a5986470838742a342a79176917061804186a981a97154749243727496))).map Grid.toRows)
private def box36647_13_gram276_run24 : Option (Grid 11) := box36647_13_gram276_run24Rows.map Grid.ofRows
private theorem box36647_13_gram276_run24_eq : (box36647_13_gram276_run16.bind (run row36647Orientation.signs 8 0x32103287318482734372874287323240312074924382327082a943a8927672a5986470838742a342a79176917061804186a981a97154749243727496)) = box36647_13_gram276_run24 := by decide +kernel

private def box36647_13_gram276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram276_run24.bind (run row36647Orientation.signs 8 0x32103287318482734372874287323240312074924382327082a943a8927672a5986470838742a342a7917691))).map Grid.toRows)
private def box36647_13_gram276_run32 : Option (Grid 11) := box36647_13_gram276_run32Rows.map Grid.ofRows
private theorem box36647_13_gram276_run32_eq : (box36647_13_gram276_run24.bind (run row36647Orientation.signs 8 0x32103287318482734372874287323240312074924382327082a943a8927672a5986470838742a342a7917691)) = box36647_13_gram276_run32 := by decide +kernel

private def box36647_13_gram276_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram276_run32.bind (run row36647Orientation.signs 8 0x32103287318482734372874287323240312074924382327082a943a8))).map Grid.toRows)
private def box36647_13_gram276_run40 : Option (Grid 11) := box36647_13_gram276_run40Rows.map Grid.ofRows
private theorem box36647_13_gram276_run40_eq : (box36647_13_gram276_run32.bind (run row36647Orientation.signs 8 0x32103287318482734372874287323240312074924382327082a943a8)) = box36647_13_gram276_run40 := by decide +kernel

private def box36647_13_gram276_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram276_run40.bind (run row36647Orientation.signs 6 0x321032873184827343728742))).map Grid.toRows)
private def box36647_13_gram276_run48 : Option (Grid 11) := box36647_13_gram276_run48Rows.map Grid.ofRows
private theorem box36647_13_gram276_run48_eq : (box36647_13_gram276_run40.bind (run row36647Orientation.signs 6 0x321032873184827343728742)) = box36647_13_gram276_run48 := by decide +kernel

private theorem box36647_13_gram276_run : box36647_13_gram274_right.bind (run row36647Orientation.signs 54 0x32103287318482734372874287323240312074924382327082a943a8927672a5986470838742a342a79176917061804186a981a97154749243727496927672a5a7917691a96140517195769498649154605250424051502142a6a4657465a165216595648654825461544251) = box36647_13_gram276_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x32103287318482734372874287323240312074924382327082a943a8927672a5986470838742a342a79176917061804186a981a97154749243727496927672a5a7917691a96140517195769498649154605250424051502142a6a4657465a165216595648654825461544251 box36647_13_gram276_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x32103287318482734372874287323240312074924382327082a943a8927672a5986470838742a342a79176917061804186a981a97154749243727496927672a5a7917691a96140517195769498649154605250424051502142a6a465 box36647_13_gram276_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x32103287318482734372874287323240312074924382327082a943a8927672a5986470838742a342a79176917061804186a981a97154749243727496927672a5a7917691a961405171957694 box36647_13_gram276_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x32103287318482734372874287323240312074924382327082a943a8927672a5986470838742a342a79176917061804186a981a97154749243727496 box36647_13_gram276_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x32103287318482734372874287323240312074924382327082a943a8927672a5986470838742a342a7917691 box36647_13_gram276_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x32103287318482734372874287323240312074924382327082a943a8 box36647_13_gram276_run40_eq (box36647_13_gram276_run48_eq))))))

def box36647_13_gram276 : Tree 11 := .close 54 0x32103287318482734372874287323240312074924382327082a943a8927672a5986470838742a342a79176917061804186a981a97154749243727496927672a5a7917691a96140517195769498649154605250424051502142a6a4657465a165216595648654825461544251
private theorem box36647_13_gram276_checked : box36647_13_gram276.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram274_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram276_run (by decide +kernel)

def box36647_13_gram274 : Tree 11 := .split 11 0x86a9a961a16561546184915481a97465986495648654 4 5 (95024492582794) box36647_13_gram275 box36647_13_gram276
private theorem box36647_13_gram274_checked : box36647_13_gram274.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram273_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram274_run box36647_13_gram274_left_eq box36647_13_gram274_right_eq box36647_13_gram275_checked box36647_13_gram276_checked

private def box36647_13_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram273_right.bind (run row36647Orientation.signs 8 0x724374924382324043a842a6927672a5a765a26582a4a462a4526542a342a791769140515021327042a621a67195a265a16591a4a462a4526152654270425042a96176514051502142a621a67495a465a16595646154))).map Grid.toRows)
private def box36647_13_gram277_run0 : Option (Grid 11) := box36647_13_gram277_run0Rows.map Grid.ofRows
private theorem box36647_13_gram277_run0_eq : (box36647_13_gram273_right.bind (run row36647Orientation.signs 8 0x724374924382324043a842a6927672a5a765a26582a4a462a4526542a342a791769140515021327042a621a67195a265a16591a4a462a4526152654270425042a96176514051502142a621a67495a465a16595646154)) = box36647_13_gram277_run0 := by decide +kernel

private def box36647_13_gram277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram277_run0.bind (run row36647Orientation.signs 8 0x724374924382324043a842a6927672a5a765a26582a4a462a4526542a342a791769140515021327042a621a67195a265a16591a4a462a4526152654270425042a96176514051))).map Grid.toRows)
private def box36647_13_gram277_run8 : Option (Grid 11) := box36647_13_gram277_run8Rows.map Grid.ofRows
private theorem box36647_13_gram277_run8_eq : (box36647_13_gram277_run0.bind (run row36647Orientation.signs 8 0x724374924382324043a842a6927672a5a765a26582a4a462a4526542a342a791769140515021327042a621a67195a265a16591a4a462a4526152654270425042a96176514051)) = box36647_13_gram277_run8 := by decide +kernel

private def box36647_13_gram277_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram277_run8.bind (run row36647Orientation.signs 8 0x724374924382324043a842a6927672a5a765a26582a4a462a4526542a342a791769140515021327042a621a67195a265a16591a4a462))).map Grid.toRows)
private def box36647_13_gram277_run16 : Option (Grid 11) := box36647_13_gram277_run16Rows.map Grid.ofRows
private theorem box36647_13_gram277_run16_eq : (box36647_13_gram277_run8.bind (run row36647Orientation.signs 8 0x724374924382324043a842a6927672a5a765a26582a4a462a4526542a342a791769140515021327042a621a67195a265a16591a4a462)) = box36647_13_gram277_run16 := by decide +kernel

private def box36647_13_gram277_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram277_run16.bind (run row36647Orientation.signs 8 0x724374924382324043a842a6927672a5a765a26582a4a462a4526542a342a791769140515021))).map Grid.toRows)
private def box36647_13_gram277_run24 : Option (Grid 11) := box36647_13_gram277_run24Rows.map Grid.ofRows
private theorem box36647_13_gram277_run24_eq : (box36647_13_gram277_run16.bind (run row36647Orientation.signs 8 0x724374924382324043a842a6927672a5a765a26582a4a462a4526542a342a791769140515021)) = box36647_13_gram277_run24 := by decide +kernel

private def box36647_13_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram277_run24.bind (run row36647Orientation.signs 8 0x724374924382324043a842a6927672a5a765a26582a4))).map Grid.toRows)
private def box36647_13_gram277_run32 : Option (Grid 11) := box36647_13_gram277_run32Rows.map Grid.ofRows
private theorem box36647_13_gram277_run32_eq : (box36647_13_gram277_run24.bind (run row36647Orientation.signs 8 0x724374924382324043a842a6927672a5a765a26582a4)) = box36647_13_gram277_run32 := by decide +kernel

private def box36647_13_gram277_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram277_run32.bind (run row36647Orientation.signs 3 0x724374924382))).map Grid.toRows)
private def box36647_13_gram277_run40 : Option (Grid 11) := box36647_13_gram277_run40Rows.map Grid.ofRows
private theorem box36647_13_gram277_run40_eq : (box36647_13_gram277_run32.bind (run row36647Orientation.signs 3 0x724374924382)) = box36647_13_gram277_run40 := by decide +kernel

private theorem box36647_13_gram277_run : box36647_13_gram273_right.bind (run row36647Orientation.signs 43 0x724374924382324043a842a6927672a5a765a26582a4a462a4526542a342a791769140515021327042a621a67195a265a16591a4a462a4526152654270425042a96176514051502142a621a67495a465a16595646154) = box36647_13_gram277_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x724374924382324043a842a6927672a5a765a26582a4a462a4526542a342a791769140515021327042a621a67195a265a16591a4a462a4526152654270425042a96176514051502142a621a67495a465a16595646154 box36647_13_gram277_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x724374924382324043a842a6927672a5a765a26582a4a462a4526542a342a791769140515021327042a621a67195a265a16591a4a462a4526152654270425042a96176514051 box36647_13_gram277_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x724374924382324043a842a6927672a5a765a26582a4a462a4526542a342a791769140515021327042a621a67195a265a16591a4a462 box36647_13_gram277_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x724374924382324043a842a6927672a5a765a26582a4a462a4526542a342a791769140515021 box36647_13_gram277_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x724374924382324043a842a6927672a5a765a26582a4 box36647_13_gram277_run32_eq (box36647_13_gram277_run40_eq)))))

def box36647_13_gram277 : Tree 11 := .close 43 0x724374924382324043a842a6927672a5a765a26582a4a462a4526542a342a791769140515021327042a621a67195a265a16591a4a462a4526152654270425042a96176514051502142a621a67495a465a16595646154
private theorem box36647_13_gram277_checked : box36647_13_gram277.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram273_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram277_run (by decide +kernel)

def box36647_13_gram273 : Tree 11 := .split 15 0xa9618254615242512154425121a9a964915482a642a69276a465a2659564 4 6 (-187858038704700) box36647_13_gram274 box36647_13_gram277
private theorem box36647_13_gram273_checked : box36647_13_gram273.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram267_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram273_run box36647_13_gram273_left_eq box36647_13_gram273_right_eq box36647_13_gram274_checked box36647_13_gram277_checked

def box36647_13_gram267 : Tree 11 := .split 0 0x0 5 6 (88835589508000) box36647_13_gram268 box36647_13_gram273
private theorem box36647_13_gram267_checked : box36647_13_gram267.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram255_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram267_run box36647_13_gram267_left_eq box36647_13_gram267_right_eq box36647_13_gram268_checked box36647_13_gram273_checked

def box36647_13_gram255 : Tree 11 := .split 1 0xa265 4 5 (88835589508000) box36647_13_gram256 box36647_13_gram267
theorem box36647_13_gram255_checked : box36647_13_gram255.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram231_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram255_run box36647_13_gram255_left_eq box36647_13_gram255_right_eq box36647_13_gram256_checked box36647_13_gram267_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
