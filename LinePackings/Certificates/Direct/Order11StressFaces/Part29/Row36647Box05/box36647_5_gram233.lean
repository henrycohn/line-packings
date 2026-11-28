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
private theorem box36647_5_gram233_run : box36647_5_gram232_left.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram232_left :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram232_left

private def box36647_5_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram232_left 0 0 4 6 (-171261116067001) false).map Grid.toRows)
private def box36647_5_gram233_left : Option (Grid 11) := box36647_5_gram233_leftRows.map Grid.ofRows
private theorem box36647_5_gram233_left_eq : splitChild? row36647Orientation.signs box36647_5_gram232_left 0 0 4 6 (-171261116067001) false = box36647_5_gram233_left := by decide +kernel

private def box36647_5_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram232_left 0 0 4 6 (-171261116067001) true).map Grid.toRows)
private def box36647_5_gram233_right : Option (Grid 11) := box36647_5_gram233_rightRows.map Grid.ofRows
private theorem box36647_5_gram233_right_eq : splitChild? row36647Orientation.signs box36647_5_gram232_left 0 0 4 6 (-171261116067001) true = box36647_5_gram233_right := by decide +kernel

private def box36647_5_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram233_left.bind (run row36647Orientation.signs 3 0x9864a4968694))).map Grid.toRows)
private def box36647_5_gram234_run0 : Option (Grid 11) := box36647_5_gram234_run0Rows.map Grid.ofRows
private theorem box36647_5_gram234_run0_eq : (box36647_5_gram233_left.bind (run row36647Orientation.signs 3 0x9864a4968694)) = box36647_5_gram234_run0 := by decide +kernel

private theorem box36647_5_gram234_run : box36647_5_gram233_left.bind (run row36647Orientation.signs 3 0x9864a4968694) = box36647_5_gram234_run0 :=
  box36647_5_gram234_run0_eq

private def box36647_5_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram234_run0 0 0 5 6 (120189499548353) false).map Grid.toRows)
private def box36647_5_gram234_left : Option (Grid 11) := box36647_5_gram234_leftRows.map Grid.ofRows
private theorem box36647_5_gram234_left_eq : splitChild? row36647Orientation.signs box36647_5_gram234_run0 0 0 5 6 (120189499548353) false = box36647_5_gram234_left := by decide +kernel

private def box36647_5_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram234_run0 0 0 5 6 (120189499548353) true).map Grid.toRows)
private def box36647_5_gram234_right : Option (Grid 11) := box36647_5_gram234_rightRows.map Grid.ofRows
private theorem box36647_5_gram234_right_eq : splitChild? row36647Orientation.signs box36647_5_gram234_run0 0 0 5 6 (120189499548353) true = box36647_5_gram234_right := by decide +kernel

private def box36647_5_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram234_left.bind (run row36647Orientation.signs 3 0x42a6a2659564))).map Grid.toRows)
private def box36647_5_gram235_run0 : Option (Grid 11) := box36647_5_gram235_run0Rows.map Grid.ofRows
private theorem box36647_5_gram235_run0_eq : (box36647_5_gram234_left.bind (run row36647Orientation.signs 3 0x42a6a2659564)) = box36647_5_gram235_run0 := by decide +kernel

private theorem box36647_5_gram235_run : box36647_5_gram234_left.bind (run row36647Orientation.signs 3 0x42a6a2659564) = box36647_5_gram235_run0 :=
  box36647_5_gram235_run0_eq

private def box36647_5_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram235_run0 0 0 4 5 (56349978900044) false).map Grid.toRows)
private def box36647_5_gram235_left : Option (Grid 11) := box36647_5_gram235_leftRows.map Grid.ofRows
private theorem box36647_5_gram235_left_eq : splitChild? row36647Orientation.signs box36647_5_gram235_run0 0 0 4 5 (56349978900044) false = box36647_5_gram235_left := by decide +kernel

private def box36647_5_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram235_run0 0 0 4 5 (56349978900044) true).map Grid.toRows)
private def box36647_5_gram235_right : Option (Grid 11) := box36647_5_gram235_rightRows.map Grid.ofRows
private theorem box36647_5_gram235_right_eq : splitChild? row36647Orientation.signs box36647_5_gram235_run0 0 0 4 5 (56349978900044) true = box36647_5_gram235_right := by decide +kernel

private def box36647_5_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram235_left.bind (run row36647Orientation.signs 8 0x42a686a42154a452645285a642a6a46586a48694a452645242a6a45264524251a051502142a6a4652154a4526452425121a6426561949154))).map Grid.toRows)
private def box36647_5_gram236_run0 : Option (Grid 11) := box36647_5_gram236_run0Rows.map Grid.ofRows
private theorem box36647_5_gram236_run0_eq : (box36647_5_gram235_left.bind (run row36647Orientation.signs 8 0x42a686a42154a452645285a642a6a46586a48694a452645242a6a45264524251a051502142a6a4652154a4526452425121a6426561949154)) = box36647_5_gram236_run0 := by decide +kernel

private def box36647_5_gram236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram236_run0.bind (run row36647Orientation.signs 8 0x42a686a42154a452645285a642a6a46586a48694a452645242a6a45264524251a051502142a6a465))).map Grid.toRows)
private def box36647_5_gram236_run8 : Option (Grid 11) := box36647_5_gram236_run8Rows.map Grid.ofRows
private theorem box36647_5_gram236_run8_eq : (box36647_5_gram236_run0.bind (run row36647Orientation.signs 8 0x42a686a42154a452645285a642a6a46586a48694a452645242a6a45264524251a051502142a6a465)) = box36647_5_gram236_run8 := by decide +kernel

private def box36647_5_gram236_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram236_run8.bind (run row36647Orientation.signs 8 0x42a686a42154a452645285a642a6a46586a48694a4526452))).map Grid.toRows)
private def box36647_5_gram236_run16 : Option (Grid 11) := box36647_5_gram236_run16Rows.map Grid.ofRows
private theorem box36647_5_gram236_run16_eq : (box36647_5_gram236_run8.bind (run row36647Orientation.signs 8 0x42a686a42154a452645285a642a6a46586a48694a4526452)) = box36647_5_gram236_run16 := by decide +kernel

private def box36647_5_gram236_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram236_run16.bind (run row36647Orientation.signs 4 0x42a686a42154a452))).map Grid.toRows)
private def box36647_5_gram236_run24 : Option (Grid 11) := box36647_5_gram236_run24Rows.map Grid.ofRows
private theorem box36647_5_gram236_run24_eq : (box36647_5_gram236_run16.bind (run row36647Orientation.signs 4 0x42a686a42154a452)) = box36647_5_gram236_run24 := by decide +kernel

private theorem box36647_5_gram236_run : box36647_5_gram235_left.bind (run row36647Orientation.signs 28 0x42a686a42154a452645285a642a6a46586a48694a452645242a6a45264524251a051502142a6a4652154a4526452425121a6426561949154) = box36647_5_gram236_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x42a686a42154a452645285a642a6a46586a48694a452645242a6a45264524251a051502142a6a4652154a4526452425121a6426561949154 box36647_5_gram236_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x42a686a42154a452645285a642a6a46586a48694a452645242a6a45264524251a051502142a6a465 box36647_5_gram236_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x42a686a42154a452645285a642a6a46586a48694a4526452 box36647_5_gram236_run16_eq (box36647_5_gram236_run24_eq)))

private def box36647_5_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram236_run24 0 0 5 6 (107421595418691) false).map Grid.toRows)
private def box36647_5_gram236_left : Option (Grid 11) := box36647_5_gram236_leftRows.map Grid.ofRows
private theorem box36647_5_gram236_left_eq : splitChild? row36647Orientation.signs box36647_5_gram236_run24 0 0 5 6 (107421595418691) false = box36647_5_gram236_left := by decide +kernel

private def box36647_5_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram236_run24 0 0 5 6 (107421595418691) true).map Grid.toRows)
private def box36647_5_gram236_right : Option (Grid 11) := box36647_5_gram236_rightRows.map Grid.ofRows
private theorem box36647_5_gram236_right_eq : splitChild? row36647Orientation.signs box36647_5_gram236_run24 0 0 5 6 (107421595418691) true = box36647_5_gram236_right := by decide +kernel

private def box36647_5_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram236_left.bind (run row36647Orientation.signs 8 0x841040a881a6a165806586a486948194a084916491546154a4526452615260524081405165418041a021502185a642a681a621a6a465a265a1658694956486546154a452645261524051))).map Grid.toRows)
private def box36647_5_gram237_run0 : Option (Grid 11) := box36647_5_gram237_run0Rows.map Grid.ofRows
private theorem box36647_5_gram237_run0_eq : (box36647_5_gram236_left.bind (run row36647Orientation.signs 8 0x841040a881a6a165806586a486948194a084916491546154a4526452615260524081405165418041a021502185a642a681a621a6a465a265a1658694956486546154a452645261524051)) = box36647_5_gram237_run0 := by decide +kernel

private def box36647_5_gram237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram237_run0.bind (run row36647Orientation.signs 8 0x841040a881a6a165806586a486948194a084916491546154a4526452615260524081405165418041a021502185a642a681a621a6a465a265a165))).map Grid.toRows)
private def box36647_5_gram237_run8 : Option (Grid 11) := box36647_5_gram237_run8Rows.map Grid.ofRows
private theorem box36647_5_gram237_run8_eq : (box36647_5_gram237_run0.bind (run row36647Orientation.signs 8 0x841040a881a6a165806586a486948194a084916491546154a4526452615260524081405165418041a021502185a642a681a621a6a465a265a165)) = box36647_5_gram237_run8 := by decide +kernel

private def box36647_5_gram237_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram237_run8.bind (run row36647Orientation.signs 8 0x841040a881a6a165806586a486948194a084916491546154a4526452615260524081405165418041a021))).map Grid.toRows)
private def box36647_5_gram237_run16 : Option (Grid 11) := box36647_5_gram237_run16Rows.map Grid.ofRows
private theorem box36647_5_gram237_run16_eq : (box36647_5_gram237_run8.bind (run row36647Orientation.signs 8 0x841040a881a6a165806586a486948194a084916491546154a4526452615260524081405165418041a021)) = box36647_5_gram237_run16 := by decide +kernel

private def box36647_5_gram237_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram237_run16.bind (run row36647Orientation.signs 8 0x841040a881a6a165806586a486948194a084916491546154a452))).map Grid.toRows)
private def box36647_5_gram237_run24 : Option (Grid 11) := box36647_5_gram237_run24Rows.map Grid.ofRows
private theorem box36647_5_gram237_run24_eq : (box36647_5_gram237_run16.bind (run row36647Orientation.signs 8 0x841040a881a6a165806586a486948194a084916491546154a452)) = box36647_5_gram237_run24 := by decide +kernel

private def box36647_5_gram237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram237_run24.bind (run row36647Orientation.signs 5 0x841040a881a6a1658065))).map Grid.toRows)
private def box36647_5_gram237_run32 : Option (Grid 11) := box36647_5_gram237_run32Rows.map Grid.ofRows
private theorem box36647_5_gram237_run32_eq : (box36647_5_gram237_run24.bind (run row36647Orientation.signs 5 0x841040a881a6a1658065)) = box36647_5_gram237_run32 := by decide +kernel

private theorem box36647_5_gram237_run : box36647_5_gram236_left.bind (run row36647Orientation.signs 37 0x841040a881a6a165806586a486948194a084916491546154a4526452615260524081405165418041a021502185a642a681a621a6a465a265a1658694956486546154a452645261524051) = box36647_5_gram237_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x841040a881a6a165806586a486948194a084916491546154a4526452615260524081405165418041a021502185a642a681a621a6a465a265a1658694956486546154a452645261524051 box36647_5_gram237_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x841040a881a6a165806586a486948194a084916491546154a4526452615260524081405165418041a021502185a642a681a621a6a465a265a165 box36647_5_gram237_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x841040a881a6a165806586a486948194a084916491546154a4526452615260524081405165418041a021 box36647_5_gram237_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x841040a881a6a165806586a486948194a084916491546154a452 box36647_5_gram237_run24_eq (box36647_5_gram237_run32_eq))))

def box36647_5_gram237 : Tree 11 := .close 37 0x841040a881a6a165806586a486948194a084916491546154a4526452615260524081405165418041a021502185a642a681a621a6a465a265a1658694956486546154a452645261524051
private theorem box36647_5_gram237_checked : box36647_5_gram237.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram236_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram237_run (by decide +kernel)

private def box36647_5_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram236_right.bind (run row36647Orientation.signs 8 0x40a8a084a452408140518041a021502142a681a6a465a265a1652165869461546452615240515021))).map Grid.toRows)
private def box36647_5_gram238_run0 : Option (Grid 11) := box36647_5_gram238_run0Rows.map Grid.ofRows
private theorem box36647_5_gram238_run0_eq : (box36647_5_gram236_right.bind (run row36647Orientation.signs 8 0x40a8a084a452408140518041a021502142a681a6a465a265a1652165869461546452615240515021)) = box36647_5_gram238_run0 := by decide +kernel

private def box36647_5_gram238_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram238_run0.bind (run row36647Orientation.signs 8 0x40a8a084a452408140518041a021502142a681a6a465a265))).map Grid.toRows)
private def box36647_5_gram238_run8 : Option (Grid 11) := box36647_5_gram238_run8Rows.map Grid.ofRows
private theorem box36647_5_gram238_run8_eq : (box36647_5_gram238_run0.bind (run row36647Orientation.signs 8 0x40a8a084a452408140518041a021502142a681a6a465a265)) = box36647_5_gram238_run8 := by decide +kernel

private def box36647_5_gram238_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram238_run8.bind (run row36647Orientation.signs 4 0x40a8a084a4524081))).map Grid.toRows)
private def box36647_5_gram238_run16 : Option (Grid 11) := box36647_5_gram238_run16Rows.map Grid.ofRows
private theorem box36647_5_gram238_run16_eq : (box36647_5_gram238_run8.bind (run row36647Orientation.signs 4 0x40a8a084a4524081)) = box36647_5_gram238_run16 := by decide +kernel

private theorem box36647_5_gram238_run : box36647_5_gram236_right.bind (run row36647Orientation.signs 20 0x40a8a084a452408140518041a021502142a681a6a465a265a1652165869461546452615240515021) = box36647_5_gram238_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x40a8a084a452408140518041a021502142a681a6a465a265a1652165869461546452615240515021 box36647_5_gram238_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x40a8a084a452408140518041a021502142a681a6a465a265 box36647_5_gram238_run8_eq (box36647_5_gram238_run16_eq))

def box36647_5_gram238 : Tree 11 := .close 20 0x40a8a084a452408140518041a021502142a681a6a465a265a1652165869461546452615240515021
private theorem box36647_5_gram238_checked : box36647_5_gram238.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram236_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram238_run (by decide +kernel)

def box36647_5_gram236 : Tree 11 := .split 28 0x42a686a42154a452645285a642a6a46586a48694a452645242a6a45264524251a051502142a6a4652154a4526452425121a6426561949154 5 6 (107421595418691) box36647_5_gram237 box36647_5_gram238
private theorem box36647_5_gram236_checked : box36647_5_gram236.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram235_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram236_run box36647_5_gram236_left_eq box36647_5_gram236_right_eq box36647_5_gram237_checked box36647_5_gram238_checked

private def box36647_5_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram235_right.bind (run row36647Orientation.signs 8 0x42a6a4652154a452645242a6a465a452645242a6a4524251a05150212154425121a6a465426561949154))).map Grid.toRows)
private def box36647_5_gram239_run0 : Option (Grid 11) := box36647_5_gram239_run0Rows.map Grid.ofRows
private theorem box36647_5_gram239_run0_eq : (box36647_5_gram235_right.bind (run row36647Orientation.signs 8 0x42a6a4652154a452645242a6a465a452645242a6a4524251a05150212154425121a6a465426561949154)) = box36647_5_gram239_run0 := by decide +kernel

private def box36647_5_gram239_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram239_run0.bind (run row36647Orientation.signs 8 0x42a6a4652154a452645242a6a465a452645242a6a4524251a051))).map Grid.toRows)
private def box36647_5_gram239_run8 : Option (Grid 11) := box36647_5_gram239_run8Rows.map Grid.ofRows
private theorem box36647_5_gram239_run8_eq : (box36647_5_gram239_run0.bind (run row36647Orientation.signs 8 0x42a6a4652154a452645242a6a465a452645242a6a4524251a051)) = box36647_5_gram239_run8 := by decide +kernel

private def box36647_5_gram239_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram239_run8.bind (run row36647Orientation.signs 5 0x42a6a4652154a4526452))).map Grid.toRows)
private def box36647_5_gram239_run16 : Option (Grid 11) := box36647_5_gram239_run16Rows.map Grid.ofRows
private theorem box36647_5_gram239_run16_eq : (box36647_5_gram239_run8.bind (run row36647Orientation.signs 5 0x42a6a4652154a4526452)) = box36647_5_gram239_run16 := by decide +kernel

private theorem box36647_5_gram239_run : box36647_5_gram235_right.bind (run row36647Orientation.signs 21 0x42a6a4652154a452645242a6a465a452645242a6a4524251a05150212154425121a6a465426561949154) = box36647_5_gram239_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x42a6a4652154a452645242a6a465a452645242a6a4524251a05150212154425121a6a465426561949154 box36647_5_gram239_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x42a6a4652154a452645242a6a465a452645242a6a4524251a051 box36647_5_gram239_run8_eq (box36647_5_gram239_run16_eq))

private def box36647_5_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram239_run16 0 0 5 6 (107421595418691) false).map Grid.toRows)
private def box36647_5_gram239_left : Option (Grid 11) := box36647_5_gram239_leftRows.map Grid.ofRows
private theorem box36647_5_gram239_left_eq : splitChild? row36647Orientation.signs box36647_5_gram239_run16 0 0 5 6 (107421595418691) false = box36647_5_gram239_left := by decide +kernel

private def box36647_5_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram239_run16 0 0 5 6 (107421595418691) true).map Grid.toRows)
private def box36647_5_gram239_right : Option (Grid 11) := box36647_5_gram239_rightRows.map Grid.ofRows
private theorem box36647_5_gram239_right_eq : splitChild? row36647Orientation.signs box36647_5_gram239_run16 0 0 5 6 (107421595418691) true = box36647_5_gram239_right := by decide +kernel

private def box36647_5_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram239_left.bind (run row36647Orientation.signs 8 0x65425461654142a6a465615464526152))).map Grid.toRows)
private def box36647_5_gram240_run0 : Option (Grid 11) := box36647_5_gram240_run0Rows.map Grid.ofRows
private theorem box36647_5_gram240_run0_eq : (box36647_5_gram239_left.bind (run row36647Orientation.signs 8 0x65425461654142a6a465615464526152)) = box36647_5_gram240_run0 := by decide +kernel

private theorem box36647_5_gram240_run : box36647_5_gram239_left.bind (run row36647Orientation.signs 8 0x65425461654142a6a465615464526152) = box36647_5_gram240_run0 :=
  box36647_5_gram240_run0_eq

def box36647_5_gram240 : Tree 11 := .close 8 0x65425461654142a6a465615464526152
private theorem box36647_5_gram240_checked : box36647_5_gram240.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram239_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram240_run (by decide +kernel)

private def box36647_5_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram239_right.bind (run row36647Orientation.signs 8 0x742040a842a672a5749595647083a4526452a74287428041a021821042a681a67495a465a16586a48694a084956461542154a462a452645240518041502142a681a6a465a265a165216586946154a4526452615240515021))).map Grid.toRows)
private def box36647_5_gram241_run0 : Option (Grid 11) := box36647_5_gram241_run0Rows.map Grid.ofRows
private theorem box36647_5_gram241_run0_eq : (box36647_5_gram239_right.bind (run row36647Orientation.signs 8 0x742040a842a672a5749595647083a4526452a74287428041a021821042a681a67495a465a16586a48694a084956461542154a462a452645240518041502142a681a6a465a265a165216586946154a4526452615240515021)) = box36647_5_gram241_run0 := by decide +kernel

private def box36647_5_gram241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram241_run0.bind (run row36647Orientation.signs 8 0x742040a842a672a5749595647083a4526452a74287428041a021821042a681a67495a465a16586a48694a084956461542154a462a452645240518041502142a681a6a465a265a165))).map Grid.toRows)
private def box36647_5_gram241_run8 : Option (Grid 11) := box36647_5_gram241_run8Rows.map Grid.ofRows
private theorem box36647_5_gram241_run8_eq : (box36647_5_gram241_run0.bind (run row36647Orientation.signs 8 0x742040a842a672a5749595647083a4526452a74287428041a021821042a681a67495a465a16586a48694a084956461542154a462a452645240518041502142a681a6a465a265a165)) = box36647_5_gram241_run8 := by decide +kernel

private def box36647_5_gram241_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram241_run8.bind (run row36647Orientation.signs 8 0x742040a842a672a5749595647083a4526452a74287428041a021821042a681a67495a465a16586a48694a084956461542154a462a4526452))).map Grid.toRows)
private def box36647_5_gram241_run16 : Option (Grid 11) := box36647_5_gram241_run16Rows.map Grid.ofRows
private theorem box36647_5_gram241_run16_eq : (box36647_5_gram241_run8.bind (run row36647Orientation.signs 8 0x742040a842a672a5749595647083a4526452a74287428041a021821042a681a67495a465a16586a48694a084956461542154a462a4526452)) = box36647_5_gram241_run16 := by decide +kernel

private def box36647_5_gram241_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram241_run16.bind (run row36647Orientation.signs 8 0x742040a842a672a5749595647083a4526452a74287428041a021821042a681a67495a465a16586a4))).map Grid.toRows)
private def box36647_5_gram241_run24 : Option (Grid 11) := box36647_5_gram241_run24Rows.map Grid.ofRows
private theorem box36647_5_gram241_run24_eq : (box36647_5_gram241_run16.bind (run row36647Orientation.signs 8 0x742040a842a672a5749595647083a4526452a74287428041a021821042a681a67495a465a16586a4)) = box36647_5_gram241_run24 := by decide +kernel

private def box36647_5_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram241_run24.bind (run row36647Orientation.signs 8 0x742040a842a672a5749595647083a4526452a74287428041))).map Grid.toRows)
private def box36647_5_gram241_run32 : Option (Grid 11) := box36647_5_gram241_run32Rows.map Grid.ofRows
private theorem box36647_5_gram241_run32_eq : (box36647_5_gram241_run24.bind (run row36647Orientation.signs 8 0x742040a842a672a5749595647083a4526452a74287428041)) = box36647_5_gram241_run32 := by decide +kernel

private def box36647_5_gram241_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram241_run32.bind (run row36647Orientation.signs 4 0x742040a842a672a5))).map Grid.toRows)
private def box36647_5_gram241_run40 : Option (Grid 11) := box36647_5_gram241_run40Rows.map Grid.ofRows
private theorem box36647_5_gram241_run40_eq : (box36647_5_gram241_run32.bind (run row36647Orientation.signs 4 0x742040a842a672a5)) = box36647_5_gram241_run40 := by decide +kernel

private theorem box36647_5_gram241_run : box36647_5_gram239_right.bind (run row36647Orientation.signs 44 0x742040a842a672a5749595647083a4526452a74287428041a021821042a681a67495a465a16586a48694a084956461542154a462a452645240518041502142a681a6a465a265a165216586946154a4526452615240515021) = box36647_5_gram241_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x742040a842a672a5749595647083a4526452a74287428041a021821042a681a67495a465a16586a48694a084956461542154a462a452645240518041502142a681a6a465a265a165216586946154a4526452615240515021 box36647_5_gram241_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x742040a842a672a5749595647083a4526452a74287428041a021821042a681a67495a465a16586a48694a084956461542154a462a452645240518041502142a681a6a465a265a165 box36647_5_gram241_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x742040a842a672a5749595647083a4526452a74287428041a021821042a681a67495a465a16586a48694a084956461542154a462a4526452 box36647_5_gram241_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x742040a842a672a5749595647083a4526452a74287428041a021821042a681a67495a465a16586a4 box36647_5_gram241_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x742040a842a672a5749595647083a4526452a74287428041 box36647_5_gram241_run32_eq (box36647_5_gram241_run40_eq)))))

def box36647_5_gram241 : Tree 11 := .close 44 0x742040a842a672a5749595647083a4526452a74287428041a021821042a681a67495a465a16586a48694a084956461542154a462a452645240518041502142a681a6a465a265a165216586946154a4526452615240515021
private theorem box36647_5_gram241_checked : box36647_5_gram241.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram239_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram241_run (by decide +kernel)

def box36647_5_gram239 : Tree 11 := .split 21 0x42a6a4652154a452645242a6a465a452645242a6a4524251a05150212154425121a6a465426561949154 5 6 (107421595418691) box36647_5_gram240 box36647_5_gram241
private theorem box36647_5_gram239_checked : box36647_5_gram239.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram235_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram239_run box36647_5_gram239_left_eq box36647_5_gram239_right_eq box36647_5_gram240_checked box36647_5_gram241_checked

def box36647_5_gram235 : Tree 11 := .split 3 0x42a6a2659564 4 5 (56349978900044) box36647_5_gram236 box36647_5_gram239
private theorem box36647_5_gram235_checked : box36647_5_gram235.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram234_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram235_run box36647_5_gram235_left_eq box36647_5_gram235_right_eq box36647_5_gram236_checked box36647_5_gram239_checked

private def box36647_5_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram234_right.bind (run row36647Orientation.signs 1 0x5062))).map Grid.toRows)
private def box36647_5_gram242_run0 : Option (Grid 11) := box36647_5_gram242_run0Rows.map Grid.ofRows
private theorem box36647_5_gram242_run0_eq : (box36647_5_gram234_right.bind (run row36647Orientation.signs 1 0x5062)) = box36647_5_gram242_run0 := by decide +kernel

private theorem box36647_5_gram242_run : box36647_5_gram234_right.bind (run row36647Orientation.signs 1 0x5062) = box36647_5_gram242_run0 :=
  box36647_5_gram242_run0_eq

private def box36647_5_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram242_run0 0 0 5 6 (132957403678015) false).map Grid.toRows)
private def box36647_5_gram242_left : Option (Grid 11) := box36647_5_gram242_leftRows.map Grid.ofRows
private theorem box36647_5_gram242_left_eq : splitChild? row36647Orientation.signs box36647_5_gram242_run0 0 0 5 6 (132957403678015) false = box36647_5_gram242_left := by decide +kernel

private def box36647_5_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram242_run0 0 0 5 6 (132957403678015) true).map Grid.toRows)
private def box36647_5_gram242_right : Option (Grid 11) := box36647_5_gram242_rightRows.map Grid.ofRows
private theorem box36647_5_gram242_right_eq : splitChild? row36647Orientation.signs box36647_5_gram242_run0 0 0 5 6 (132957403678015) true = box36647_5_gram242_right := by decide +kernel

private def box36647_5_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram242_left.bind (run row36647Orientation.signs 8 0xa465a4524265a052425142a6927621a5a26595647652))).map Grid.toRows)
private def box36647_5_gram243_run0 : Option (Grid 11) := box36647_5_gram243_run0Rows.map Grid.ofRows
private theorem box36647_5_gram243_run0_eq : (box36647_5_gram242_left.bind (run row36647Orientation.signs 8 0xa465a4524265a052425142a6927621a5a26595647652)) = box36647_5_gram243_run0 := by decide +kernel

private def box36647_5_gram243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram243_run0.bind (run row36647Orientation.signs 3 0xa465a4524265))).map Grid.toRows)
private def box36647_5_gram243_run8 : Option (Grid 11) := box36647_5_gram243_run8Rows.map Grid.ofRows
private theorem box36647_5_gram243_run8_eq : (box36647_5_gram243_run0.bind (run row36647Orientation.signs 3 0xa465a4524265)) = box36647_5_gram243_run8 := by decide +kernel

private theorem box36647_5_gram243_run : box36647_5_gram242_left.bind (run row36647Orientation.signs 11 0xa465a4524265a052425142a6927621a5a26595647652) = box36647_5_gram243_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0xa465a4524265a052425142a6927621a5a26595647652 box36647_5_gram243_run0_eq (box36647_5_gram243_run8_eq)

private def box36647_5_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram243_run8 0 0 4 5 (56349978900044) false).map Grid.toRows)
private def box36647_5_gram243_left : Option (Grid 11) := box36647_5_gram243_leftRows.map Grid.ofRows
private theorem box36647_5_gram243_left_eq : splitChild? row36647Orientation.signs box36647_5_gram243_run8 0 0 4 5 (56349978900044) false = box36647_5_gram243_left := by decide +kernel

private def box36647_5_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram243_run8 0 0 4 5 (56349978900044) true).map Grid.toRows)
private def box36647_5_gram243_right : Option (Grid 11) := box36647_5_gram243_rightRows.map Grid.ofRows
private theorem box36647_5_gram243_right_eq : splitChild? row36647Orientation.signs box36647_5_gram243_run8 0 0 4 5 (56349978900044) true = box36647_5_gram243_right := by decide +kernel

private def box36647_5_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram243_left.bind (run row36647Orientation.signs 8 0x40a8a465a084a4526452a06140518041502142a681a6a465a16521658694a4526052506140516154645261526052425150212154425121a6426561949154))).map Grid.toRows)
private def box36647_5_gram244_run0 : Option (Grid 11) := box36647_5_gram244_run0Rows.map Grid.ofRows
private theorem box36647_5_gram244_run0_eq : (box36647_5_gram243_left.bind (run row36647Orientation.signs 8 0x40a8a465a084a4526452a06140518041502142a681a6a465a16521658694a4526052506140516154645261526052425150212154425121a6426561949154)) = box36647_5_gram244_run0 := by decide +kernel

private def box36647_5_gram244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram244_run0.bind (run row36647Orientation.signs 8 0x40a8a465a084a4526452a06140518041502142a681a6a465a16521658694a4526052506140516154645261526052))).map Grid.toRows)
private def box36647_5_gram244_run8 : Option (Grid 11) := box36647_5_gram244_run8Rows.map Grid.ofRows
private theorem box36647_5_gram244_run8_eq : (box36647_5_gram244_run0.bind (run row36647Orientation.signs 8 0x40a8a465a084a4526452a06140518041502142a681a6a465a16521658694a4526052506140516154645261526052)) = box36647_5_gram244_run8 := by decide +kernel

private def box36647_5_gram244_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram244_run8.bind (run row36647Orientation.signs 8 0x40a8a465a084a4526452a06140518041502142a681a6a465a16521658694))).map Grid.toRows)
private def box36647_5_gram244_run16 : Option (Grid 11) := box36647_5_gram244_run16Rows.map Grid.ofRows
private theorem box36647_5_gram244_run16_eq : (box36647_5_gram244_run8.bind (run row36647Orientation.signs 8 0x40a8a465a084a4526452a06140518041502142a681a6a465a16521658694)) = box36647_5_gram244_run16 := by decide +kernel

private def box36647_5_gram244_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram244_run16.bind (run row36647Orientation.signs 7 0x40a8a465a084a4526452a0614051))).map Grid.toRows)
private def box36647_5_gram244_run24 : Option (Grid 11) := box36647_5_gram244_run24Rows.map Grid.ofRows
private theorem box36647_5_gram244_run24_eq : (box36647_5_gram244_run16.bind (run row36647Orientation.signs 7 0x40a8a465a084a4526452a0614051)) = box36647_5_gram244_run24 := by decide +kernel

private theorem box36647_5_gram244_run : box36647_5_gram243_left.bind (run row36647Orientation.signs 31 0x40a8a465a084a4526452a06140518041502142a681a6a465a16521658694a4526052506140516154645261526052425150212154425121a6426561949154) = box36647_5_gram244_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x40a8a465a084a4526452a06140518041502142a681a6a465a16521658694a4526052506140516154645261526052425150212154425121a6426561949154 box36647_5_gram244_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x40a8a465a084a4526452a06140518041502142a681a6a465a16521658694a4526052506140516154645261526052 box36647_5_gram244_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x40a8a465a084a4526452a06140518041502142a681a6a465a16521658694 box36647_5_gram244_run16_eq (box36647_5_gram244_run24_eq)))

def box36647_5_gram244 : Tree 11 := .close 31 0x40a8a465a084a4526452a06140518041502142a681a6a465a16521658694a4526052506140516154645261526052425150212154425121a6426561949154
private theorem box36647_5_gram244_checked : box36647_5_gram244.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram243_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram244_run (by decide +kernel)

private def box36647_5_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram243_right.bind (run row36647Orientation.signs 8 0xa120a210a083a342a0618041321081a943a89154a3929562605293a192a1a96150614051502131203210a465a165216591546154a45264526152425131202154425121a94265a96495649154a452))).map Grid.toRows)
private def box36647_5_gram245_run0 : Option (Grid 11) := box36647_5_gram245_run0Rows.map Grid.ofRows
private theorem box36647_5_gram245_run0_eq : (box36647_5_gram243_right.bind (run row36647Orientation.signs 8 0xa120a210a083a342a0618041321081a943a89154a3929562605293a192a1a96150614051502131203210a465a165216591546154a45264526152425131202154425121a94265a96495649154a452)) = box36647_5_gram245_run0 := by decide +kernel

private def box36647_5_gram245_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram245_run0.bind (run row36647Orientation.signs 8 0xa120a210a083a342a0618041321081a943a89154a3929562605293a192a1a96150614051502131203210a465a165216591546154a4526452615242513120))).map Grid.toRows)
private def box36647_5_gram245_run8 : Option (Grid 11) := box36647_5_gram245_run8Rows.map Grid.ofRows
private theorem box36647_5_gram245_run8_eq : (box36647_5_gram245_run0.bind (run row36647Orientation.signs 8 0xa120a210a083a342a0618041321081a943a89154a3929562605293a192a1a96150614051502131203210a465a165216591546154a4526452615242513120)) = box36647_5_gram245_run8 := by decide +kernel

private def box36647_5_gram245_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram245_run8.bind (run row36647Orientation.signs 8 0xa120a210a083a342a0618041321081a943a89154a3929562605293a192a1a96150614051502131203210a465a165))).map Grid.toRows)
private def box36647_5_gram245_run16 : Option (Grid 11) := box36647_5_gram245_run16Rows.map Grid.ofRows
private theorem box36647_5_gram245_run16_eq : (box36647_5_gram245_run8.bind (run row36647Orientation.signs 8 0xa120a210a083a342a0618041321081a943a89154a3929562605293a192a1a96150614051502131203210a465a165)) = box36647_5_gram245_run16 := by decide +kernel

private def box36647_5_gram245_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram245_run16.bind (run row36647Orientation.signs 8 0xa120a210a083a342a0618041321081a943a89154a3929562605293a192a1))).map Grid.toRows)
private def box36647_5_gram245_run24 : Option (Grid 11) := box36647_5_gram245_run24Rows.map Grid.ofRows
private theorem box36647_5_gram245_run24_eq : (box36647_5_gram245_run16.bind (run row36647Orientation.signs 8 0xa120a210a083a342a0618041321081a943a89154a3929562605293a192a1)) = box36647_5_gram245_run24 := by decide +kernel

private def box36647_5_gram245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram245_run24.bind (run row36647Orientation.signs 7 0xa120a210a083a342a06180413210))).map Grid.toRows)
private def box36647_5_gram245_run32 : Option (Grid 11) := box36647_5_gram245_run32Rows.map Grid.ofRows
private theorem box36647_5_gram245_run32_eq : (box36647_5_gram245_run24.bind (run row36647Orientation.signs 7 0xa120a210a083a342a06180413210)) = box36647_5_gram245_run32 := by decide +kernel

private theorem box36647_5_gram245_run : box36647_5_gram243_right.bind (run row36647Orientation.signs 39 0xa120a210a083a342a0618041321081a943a89154a3929562605293a192a1a96150614051502131203210a465a165216591546154a45264526152425131202154425121a94265a96495649154a452) = box36647_5_gram245_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0xa120a210a083a342a0618041321081a943a89154a3929562605293a192a1a96150614051502131203210a465a165216591546154a45264526152425131202154425121a94265a96495649154a452 box36647_5_gram245_run0_eq (run_from_eq row36647Orientation.signs 8 23 0xa120a210a083a342a0618041321081a943a89154a3929562605293a192a1a96150614051502131203210a465a165216591546154a4526452615242513120 box36647_5_gram245_run8_eq (run_from_eq row36647Orientation.signs 8 15 0xa120a210a083a342a0618041321081a943a89154a3929562605293a192a1a96150614051502131203210a465a165 box36647_5_gram245_run16_eq (run_from_eq row36647Orientation.signs 8 7 0xa120a210a083a342a0618041321081a943a89154a3929562605293a192a1 box36647_5_gram245_run24_eq (box36647_5_gram245_run32_eq))))

def box36647_5_gram245 : Tree 11 := .close 39 0xa120a210a083a342a0618041321081a943a89154a3929562605293a192a1a96150614051502131203210a465a165216591546154a45264526152425131202154425121a94265a96495649154a452
private theorem box36647_5_gram245_checked : box36647_5_gram245.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram243_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram245_run (by decide +kernel)

def box36647_5_gram243 : Tree 11 := .split 11 0xa465a4524265a052425142a6927621a5a26595647652 4 5 (56349978900044) box36647_5_gram244 box36647_5_gram245
private theorem box36647_5_gram243_checked : box36647_5_gram243.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram242_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram243_run box36647_5_gram243_left_eq box36647_5_gram243_right_eq box36647_5_gram244_checked box36647_5_gram245_checked

private def box36647_5_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram242_right.bind (run row36647Orientation.signs 7 0x615285a6927621a5a26595647652))).map Grid.toRows)
private def box36647_5_gram246_run0 : Option (Grid 11) := box36647_5_gram246_run0Rows.map Grid.ofRows
private theorem box36647_5_gram246_run0_eq : (box36647_5_gram242_right.bind (run row36647Orientation.signs 7 0x615285a6927621a5a26595647652)) = box36647_5_gram246_run0 := by decide +kernel

private theorem box36647_5_gram246_run : box36647_5_gram242_right.bind (run row36647Orientation.signs 7 0x615285a6927621a5a26595647652) = box36647_5_gram246_run0 :=
  box36647_5_gram246_run0_eq

private def box36647_5_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram246_run0 0 0 4 5 (56349978900044) false).map Grid.toRows)
private def box36647_5_gram246_left : Option (Grid 11) := box36647_5_gram246_leftRows.map Grid.ofRows
private theorem box36647_5_gram246_left_eq : splitChild? row36647Orientation.signs box36647_5_gram246_run0 0 0 4 5 (56349978900044) false = box36647_5_gram246_left := by decide +kernel

private def box36647_5_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram246_run0 0 0 4 5 (56349978900044) true).map Grid.toRows)
private def box36647_5_gram246_right : Option (Grid 11) := box36647_5_gram246_rightRows.map Grid.ofRows
private theorem box36647_5_gram246_right_eq : splitChild? row36647Orientation.signs box36647_5_gram246_run0 0 0 4 5 (56349978900044) true = box36647_5_gram246_right := by decide +kernel

private def box36647_5_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram246_left.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342804143a842968154a39292a1a9614051a021321085a981a9a16591549562615292a1a961502131203210915421549562a452615292a1a961425131209154215495626152a05292a1a96121a642656194915442a6a465a96495644251))).map Grid.toRows)
private def box36647_5_gram247_run0 : Option (Grid 11) := box36647_5_gram247_run0Rows.map Grid.ofRows
private theorem box36647_5_gram247_run0_eq : (box36647_5_gram246_left.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342804143a842968154a39292a1a9614051a021321085a981a9a16591549562615292a1a961502131203210915421549562a452615292a1a961425131209154215495626152a05292a1a96121a642656194915442a6a465a96495644251)) = box36647_5_gram247_run0 := by decide +kernel

private def box36647_5_gram247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram247_run0.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342804143a842968154a39292a1a9614051a021321085a981a9a16591549562615292a1a961502131203210915421549562a452615292a1a961425131209154215495626152a05292a1a96121a6))).map Grid.toRows)
private def box36647_5_gram247_run8 : Option (Grid 11) := box36647_5_gram247_run8Rows.map Grid.ofRows
private theorem box36647_5_gram247_run8_eq : (box36647_5_gram247_run0.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342804143a842968154a39292a1a9614051a021321085a981a9a16591549562615292a1a961502131203210915421549562a452615292a1a961425131209154215495626152a05292a1a96121a6)) = box36647_5_gram247_run8 := by decide +kernel

private def box36647_5_gram247_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram247_run8.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342804143a842968154a39292a1a9614051a021321085a981a9a16591549562615292a1a961502131203210915421549562a452615292a1a96142513120))).map Grid.toRows)
private def box36647_5_gram247_run16 : Option (Grid 11) := box36647_5_gram247_run16Rows.map Grid.ofRows
private theorem box36647_5_gram247_run16_eq : (box36647_5_gram247_run8.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342804143a842968154a39292a1a9614051a021321085a981a9a16591549562615292a1a961502131203210915421549562a452615292a1a96142513120)) = box36647_5_gram247_run16 := by decide +kernel

private def box36647_5_gram247_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram247_run16.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342804143a842968154a39292a1a9614051a021321085a981a9a16591549562615292a1a9615021312032109154))).map Grid.toRows)
private def box36647_5_gram247_run24 : Option (Grid 11) := box36647_5_gram247_run24Rows.map Grid.ofRows
private theorem box36647_5_gram247_run24_eq : (box36647_5_gram247_run16.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342804143a842968154a39292a1a9614051a021321085a981a9a16591549562615292a1a9615021312032109154)) = box36647_5_gram247_run24 := by decide +kernel

private def box36647_5_gram247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram247_run24.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342804143a842968154a39292a1a9614051a021321085a981a9a1659154))).map Grid.toRows)
private def box36647_5_gram247_run32 : Option (Grid 11) := box36647_5_gram247_run32Rows.map Grid.ofRows
private theorem box36647_5_gram247_run32_eq : (box36647_5_gram247_run24.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342804143a842968154a39292a1a9614051a021321085a981a9a1659154)) = box36647_5_gram247_run32 := by decide +kernel

private def box36647_5_gram247_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram247_run32.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342804143a842968154a39292a1))).map Grid.toRows)
private def box36647_5_gram247_run40 : Option (Grid 11) := box36647_5_gram247_run40Rows.map Grid.ofRows
private theorem box36647_5_gram247_run40_eq : (box36647_5_gram247_run32.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342804143a842968154a39292a1)) = box36647_5_gram247_run40 := by decide +kernel

private def box36647_5_gram247_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram247_run40.bind (run row36647Orientation.signs 3 0xa120a2102154))).map Grid.toRows)
private def box36647_5_gram247_run48 : Option (Grid 11) := box36647_5_gram247_run48Rows.map Grid.ofRows
private theorem box36647_5_gram247_run48_eq : (box36647_5_gram247_run40.bind (run row36647Orientation.signs 3 0xa120a2102154)) = box36647_5_gram247_run48 := by decide +kernel

private theorem box36647_5_gram247_run : box36647_5_gram246_left.bind (run row36647Orientation.signs 51 0xa120a2102154a083a342804143a842968154a39292a1a9614051a021321085a981a9a16591549562615292a1a961502131203210915421549562a452615292a1a961425131209154215495626152a05292a1a96121a642656194915442a6a465a96495644251) = box36647_5_gram247_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0xa120a2102154a083a342804143a842968154a39292a1a9614051a021321085a981a9a16591549562615292a1a961502131203210915421549562a452615292a1a961425131209154215495626152a05292a1a96121a642656194915442a6a465a96495644251 box36647_5_gram247_run0_eq (run_from_eq row36647Orientation.signs 8 35 0xa120a2102154a083a342804143a842968154a39292a1a9614051a021321085a981a9a16591549562615292a1a961502131203210915421549562a452615292a1a961425131209154215495626152a05292a1a96121a6 box36647_5_gram247_run8_eq (run_from_eq row36647Orientation.signs 8 27 0xa120a2102154a083a342804143a842968154a39292a1a9614051a021321085a981a9a16591549562615292a1a961502131203210915421549562a452615292a1a96142513120 box36647_5_gram247_run16_eq (run_from_eq row36647Orientation.signs 8 19 0xa120a2102154a083a342804143a842968154a39292a1a9614051a021321085a981a9a16591549562615292a1a9615021312032109154 box36647_5_gram247_run24_eq (run_from_eq row36647Orientation.signs 8 11 0xa120a2102154a083a342804143a842968154a39292a1a9614051a021321085a981a9a1659154 box36647_5_gram247_run32_eq (run_from_eq row36647Orientation.signs 8 3 0xa120a2102154a083a342804143a842968154a39292a1 box36647_5_gram247_run40_eq (box36647_5_gram247_run48_eq))))))

def box36647_5_gram247 : Tree 11 := .close 51 0xa120a2102154a083a342804143a842968154a39292a1a9614051a021321085a981a9a16591549562615292a1a961502131203210915421549562a452615292a1a961425131209154215495626152a05292a1a96121a642656194915442a6a465a96495644251
private theorem box36647_5_gram247_checked : box36647_5_gram247.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram246_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram247_run (by decide +kernel)

private def box36647_5_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram246_right.bind (run row36647Orientation.signs 8 0x10828052504250418120821085a982a94296927640859854815421548054956292a176914081a96140518041502185a981a982a642967195716561949854925491542154956292a1a96140518541502185a981a94296619498549154215491a29562615292a1a961425121a942966194915491a2956292a1a9616194a9649154))).map Grid.toRows)
private def box36647_5_gram248_run0 : Option (Grid 11) := box36647_5_gram248_run0Rows.map Grid.ofRows
private theorem box36647_5_gram248_run0_eq : (box36647_5_gram246_right.bind (run row36647Orientation.signs 8 0x10828052504250418120821085a982a94296927640859854815421548054956292a176914081a96140518041502185a981a982a642967195716561949854925491542154956292a1a96140518541502185a981a94296619498549154215491a29562615292a1a961425121a942966194915491a2956292a1a9616194a9649154)) = box36647_5_gram248_run0 := by decide +kernel

private def box36647_5_gram248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram248_run0.bind (run row36647Orientation.signs 8 0x10828052504250418120821085a982a94296927640859854815421548054956292a176914081a96140518041502185a981a982a642967195716561949854925491542154956292a1a96140518541502185a981a94296619498549154215491a29562615292a1a961425121a942966194))).map Grid.toRows)
private def box36647_5_gram248_run8 : Option (Grid 11) := box36647_5_gram248_run8Rows.map Grid.ofRows
private theorem box36647_5_gram248_run8_eq : (box36647_5_gram248_run0.bind (run row36647Orientation.signs 8 0x10828052504250418120821085a982a94296927640859854815421548054956292a176914081a96140518041502185a981a982a642967195716561949854925491542154956292a1a96140518541502185a981a94296619498549154215491a29562615292a1a961425121a942966194)) = box36647_5_gram248_run8 := by decide +kernel

private def box36647_5_gram248_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram248_run8.bind (run row36647Orientation.signs 8 0x10828052504250418120821085a982a94296927640859854815421548054956292a176914081a96140518041502185a981a982a642967195716561949854925491542154956292a1a96140518541502185a981a94296619498549154215491a2))).map Grid.toRows)
private def box36647_5_gram248_run16 : Option (Grid 11) := box36647_5_gram248_run16Rows.map Grid.ofRows
private theorem box36647_5_gram248_run16_eq : (box36647_5_gram248_run8.bind (run row36647Orientation.signs 8 0x10828052504250418120821085a982a94296927640859854815421548054956292a176914081a96140518041502185a981a982a642967195716561949854925491542154956292a1a96140518541502185a981a94296619498549154215491a2)) = box36647_5_gram248_run16 := by decide +kernel

private def box36647_5_gram248_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram248_run16.bind (run row36647Orientation.signs 8 0x10828052504250418120821085a982a94296927640859854815421548054956292a176914081a96140518041502185a981a982a642967195716561949854925491542154956292a1a961405185415021))).map Grid.toRows)
private def box36647_5_gram248_run24 : Option (Grid 11) := box36647_5_gram248_run24Rows.map Grid.ofRows
private theorem box36647_5_gram248_run24_eq : (box36647_5_gram248_run16.bind (run row36647Orientation.signs 8 0x10828052504250418120821085a982a94296927640859854815421548054956292a176914081a96140518041502185a981a982a642967195716561949854925491542154956292a1a961405185415021)) = box36647_5_gram248_run24 := by decide +kernel

private def box36647_5_gram248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram248_run24.bind (run row36647Orientation.signs 8 0x10828052504250418120821085a982a94296927640859854815421548054956292a176914081a96140518041502185a981a982a6429671957165619498549254))).map Grid.toRows)
private def box36647_5_gram248_run32 : Option (Grid 11) := box36647_5_gram248_run32Rows.map Grid.ofRows
private theorem box36647_5_gram248_run32_eq : (box36647_5_gram248_run24.bind (run row36647Orientation.signs 8 0x10828052504250418120821085a982a94296927640859854815421548054956292a176914081a96140518041502185a981a982a6429671957165619498549254)) = box36647_5_gram248_run32 := by decide +kernel

private def box36647_5_gram248_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram248_run32.bind (run row36647Orientation.signs 8 0x10828052504250418120821085a982a94296927640859854815421548054956292a176914081a96140518041502185a9))).map Grid.toRows)
private def box36647_5_gram248_run40 : Option (Grid 11) := box36647_5_gram248_run40Rows.map Grid.ofRows
private theorem box36647_5_gram248_run40_eq : (box36647_5_gram248_run32.bind (run row36647Orientation.signs 8 0x10828052504250418120821085a982a94296927640859854815421548054956292a176914081a96140518041502185a9)) = box36647_5_gram248_run40 := by decide +kernel

private def box36647_5_gram248_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram248_run40.bind (run row36647Orientation.signs 8 0x10828052504250418120821085a982a942969276408598548154215480549562))).map Grid.toRows)
private def box36647_5_gram248_run48 : Option (Grid 11) := box36647_5_gram248_run48Rows.map Grid.ofRows
private theorem box36647_5_gram248_run48_eq : (box36647_5_gram248_run40.bind (run row36647Orientation.signs 8 0x10828052504250418120821085a982a942969276408598548154215480549562)) = box36647_5_gram248_run48 := by decide +kernel

private def box36647_5_gram248_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram248_run48.bind (run row36647Orientation.signs 8 0x10828052504250418120821085a982a9))).map Grid.toRows)
private def box36647_5_gram248_run56 : Option (Grid 11) := box36647_5_gram248_run56Rows.map Grid.ofRows
private theorem box36647_5_gram248_run56_eq : (box36647_5_gram248_run48.bind (run row36647Orientation.signs 8 0x10828052504250418120821085a982a9)) = box36647_5_gram248_run56 := by decide +kernel

private theorem box36647_5_gram248_run : box36647_5_gram246_right.bind (run row36647Orientation.signs 64 0x10828052504250418120821085a982a94296927640859854815421548054956292a176914081a96140518041502185a981a982a642967195716561949854925491542154956292a1a96140518541502185a981a94296619498549154215491a29562615292a1a961425121a942966194915491a2956292a1a9616194a9649154) = box36647_5_gram248_run56 :=
  run_from_eq row36647Orientation.signs 8 56 0x10828052504250418120821085a982a94296927640859854815421548054956292a176914081a96140518041502185a981a982a642967195716561949854925491542154956292a1a96140518541502185a981a94296619498549154215491a29562615292a1a961425121a942966194915491a2956292a1a9616194a9649154 box36647_5_gram248_run0_eq (run_from_eq row36647Orientation.signs 8 48 0x10828052504250418120821085a982a94296927640859854815421548054956292a176914081a96140518041502185a981a982a642967195716561949854925491542154956292a1a96140518541502185a981a94296619498549154215491a29562615292a1a961425121a942966194 box36647_5_gram248_run8_eq (run_from_eq row36647Orientation.signs 8 40 0x10828052504250418120821085a982a94296927640859854815421548054956292a176914081a96140518041502185a981a982a642967195716561949854925491542154956292a1a96140518541502185a981a94296619498549154215491a2 box36647_5_gram248_run16_eq (run_from_eq row36647Orientation.signs 8 32 0x10828052504250418120821085a982a94296927640859854815421548054956292a176914081a96140518041502185a981a982a642967195716561949854925491542154956292a1a961405185415021 box36647_5_gram248_run24_eq (run_from_eq row36647Orientation.signs 8 24 0x10828052504250418120821085a982a94296927640859854815421548054956292a176914081a96140518041502185a981a982a6429671957165619498549254 box36647_5_gram248_run32_eq (run_from_eq row36647Orientation.signs 8 16 0x10828052504250418120821085a982a94296927640859854815421548054956292a176914081a96140518041502185a9 box36647_5_gram248_run40_eq (run_from_eq row36647Orientation.signs 8 8 0x10828052504250418120821085a982a942969276408598548154215480549562 box36647_5_gram248_run48_eq (box36647_5_gram248_run56_eq)))))))

def box36647_5_gram248 : Tree 11 := .close 64 0x10828052504250418120821085a982a94296927640859854815421548054956292a176914081a96140518041502185a981a982a642967195716561949854925491542154956292a1a96140518541502185a981a94296619498549154215491a29562615292a1a961425121a942966194915491a2956292a1a9616194a9649154
private theorem box36647_5_gram248_checked : box36647_5_gram248.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram246_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram248_run (by decide +kernel)

def box36647_5_gram246 : Tree 11 := .split 7 0x615285a6927621a5a26595647652 4 5 (56349978900044) box36647_5_gram247 box36647_5_gram248
private theorem box36647_5_gram246_checked : box36647_5_gram246.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram242_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram246_run box36647_5_gram246_left_eq box36647_5_gram246_right_eq box36647_5_gram247_checked box36647_5_gram248_checked

def box36647_5_gram242 : Tree 11 := .split 1 0x5062 5 6 (132957403678015) box36647_5_gram243 box36647_5_gram246
private theorem box36647_5_gram242_checked : box36647_5_gram242.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram234_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram242_run box36647_5_gram242_left_eq box36647_5_gram242_right_eq box36647_5_gram243_checked box36647_5_gram246_checked

def box36647_5_gram234 : Tree 11 := .split 3 0x9864a4968694 5 6 (120189499548353) box36647_5_gram235 box36647_5_gram242
private theorem box36647_5_gram234_checked : box36647_5_gram234.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram233_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram234_run box36647_5_gram234_left_eq box36647_5_gram234_right_eq box36647_5_gram235_checked box36647_5_gram242_checked

private def box36647_5_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram233_right.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_5_gram249_run0 : Option (Grid 11) := box36647_5_gram249_run0Rows.map Grid.ofRows
private theorem box36647_5_gram249_run0_eq : (box36647_5_gram233_right.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_5_gram249_run0 := by decide +kernel

private theorem box36647_5_gram249_run : box36647_5_gram233_right.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_5_gram249_run0 :=
  box36647_5_gram249_run0_eq

private def box36647_5_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram249_run0 0 0 5 6 (120189499548353) false).map Grid.toRows)
private def box36647_5_gram249_left : Option (Grid 11) := box36647_5_gram249_leftRows.map Grid.ofRows
private theorem box36647_5_gram249_left_eq : splitChild? row36647Orientation.signs box36647_5_gram249_run0 0 0 5 6 (120189499548353) false = box36647_5_gram249_left := by decide +kernel

private def box36647_5_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram249_run0 0 0 5 6 (120189499548353) true).map Grid.toRows)
private def box36647_5_gram249_right : Option (Grid 11) := box36647_5_gram249_rightRows.map Grid.ofRows
private theorem box36647_5_gram249_right_eq : splitChild? row36647Orientation.signs box36647_5_gram249_run0 0 0 5 6 (120189499548353) true = box36647_5_gram249_right := by decide +kernel

private def box36647_5_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram249_left.bind (run row36647Orientation.signs 6 0x6542425142a621a6a465a265))).map Grid.toRows)
private def box36647_5_gram250_run0 : Option (Grid 11) := box36647_5_gram250_run0Rows.map Grid.ofRows
private theorem box36647_5_gram250_run0_eq : (box36647_5_gram249_left.bind (run row36647Orientation.signs 6 0x6542425142a621a6a465a265)) = box36647_5_gram250_run0 := by decide +kernel

private theorem box36647_5_gram250_run : box36647_5_gram249_left.bind (run row36647Orientation.signs 6 0x6542425142a621a6a465a265) = box36647_5_gram250_run0 :=
  box36647_5_gram250_run0_eq

def box36647_5_gram250 : Tree 11 := .close 6 0x6542425142a621a6a465a265
private theorem box36647_5_gram250_checked : box36647_5_gram250.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram249_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram250_run (by decide +kernel)

private def box36647_5_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram249_right.bind (run row36647Orientation.signs 6 0x9154615242a621a5a2659564))).map Grid.toRows)
private def box36647_5_gram251_run0 : Option (Grid 11) := box36647_5_gram251_run0Rows.map Grid.ofRows
private theorem box36647_5_gram251_run0_eq : (box36647_5_gram249_right.bind (run row36647Orientation.signs 6 0x9154615242a621a5a2659564)) = box36647_5_gram251_run0 := by decide +kernel

private theorem box36647_5_gram251_run : box36647_5_gram249_right.bind (run row36647Orientation.signs 6 0x9154615242a621a5a2659564) = box36647_5_gram251_run0 :=
  box36647_5_gram251_run0_eq

private def box36647_5_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram251_run0 0 0 4 6 (-158493211937339) false).map Grid.toRows)
private def box36647_5_gram251_left : Option (Grid 11) := box36647_5_gram251_leftRows.map Grid.ofRows
private theorem box36647_5_gram251_left_eq : splitChild? row36647Orientation.signs box36647_5_gram251_run0 0 0 4 6 (-158493211937339) false = box36647_5_gram251_left := by decide +kernel

private def box36647_5_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram251_run0 0 0 4 6 (-158493211937339) true).map Grid.toRows)
private def box36647_5_gram251_right : Option (Grid 11) := box36647_5_gram251_rightRows.map Grid.ofRows
private theorem box36647_5_gram251_right_eq : splitChild? row36647Orientation.signs box36647_5_gram251_run0 0 0 4 6 (-158493211937339) true = box36647_5_gram251_right := by decide +kernel

private def box36647_5_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram251_left.bind (run row36647Orientation.signs 7 0x526454626542425121a642656194))).map Grid.toRows)
private def box36647_5_gram252_run0 : Option (Grid 11) := box36647_5_gram252_run0Rows.map Grid.ofRows
private theorem box36647_5_gram252_run0_eq : (box36647_5_gram251_left.bind (run row36647Orientation.signs 7 0x526454626542425121a642656194)) = box36647_5_gram252_run0 := by decide +kernel

private theorem box36647_5_gram252_run : box36647_5_gram251_left.bind (run row36647Orientation.signs 7 0x526454626542425121a642656194) = box36647_5_gram252_run0 :=
  box36647_5_gram252_run0_eq

def box36647_5_gram252 : Tree 11 := .close 7 0x526454626542425121a642656194
private theorem box36647_5_gram252_checked : box36647_5_gram252.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram251_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram252_run (by decide +kernel)

private def box36647_5_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram251_right.bind (run row36647Orientation.signs 3 0x654242514265))).map Grid.toRows)
private def box36647_5_gram253_run0 : Option (Grid 11) := box36647_5_gram253_run0Rows.map Grid.ofRows
private theorem box36647_5_gram253_run0_eq : (box36647_5_gram251_right.bind (run row36647Orientation.signs 3 0x654242514265)) = box36647_5_gram253_run0 := by decide +kernel

private theorem box36647_5_gram253_run : box36647_5_gram251_right.bind (run row36647Orientation.signs 3 0x654242514265) = box36647_5_gram253_run0 :=
  box36647_5_gram253_run0_eq

def box36647_5_gram253 : Tree 11 := .close 3 0x654242514265
private theorem box36647_5_gram253_checked : box36647_5_gram253.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram251_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram253_run (by decide +kernel)

def box36647_5_gram251 : Tree 11 := .split 6 0x9154615242a621a5a2659564 4 6 (-158493211937339) box36647_5_gram252 box36647_5_gram253
private theorem box36647_5_gram251_checked : box36647_5_gram251.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram249_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram251_run box36647_5_gram251_left_eq box36647_5_gram251_right_eq box36647_5_gram252_checked box36647_5_gram253_checked

def box36647_5_gram249 : Tree 11 := .split 3 0x619491549564 5 6 (120189499548353) box36647_5_gram250 box36647_5_gram251
private theorem box36647_5_gram249_checked : box36647_5_gram249.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram233_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram249_run box36647_5_gram249_left_eq box36647_5_gram249_right_eq box36647_5_gram250_checked box36647_5_gram251_checked

def box36647_5_gram233 : Tree 11 := .split 0 0x0 4 6 (-171261116067001) box36647_5_gram234 box36647_5_gram249
theorem box36647_5_gram233_checked : box36647_5_gram233.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram232_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram233_run box36647_5_gram233_left_eq box36647_5_gram233_right_eq box36647_5_gram234_checked box36647_5_gram249_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
