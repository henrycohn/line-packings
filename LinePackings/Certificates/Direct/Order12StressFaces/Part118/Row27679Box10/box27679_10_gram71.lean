module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.Bounds

/-! # Gram checks for row 27679 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram70_left.bind (run row27679Orientation.signs 6 0x213032102130327173417531))).map Grid.toRows)
private def box27679_10_gram71_run0 : Option (Grid 12) := box27679_10_gram71_run0Rows.map Grid.ofRows
private theorem box27679_10_gram71_run0_eq : (box27679_10_gram70_left.bind (run row27679Orientation.signs 6 0x213032102130327173417531)) = box27679_10_gram71_run0 := by decide +kernel

private theorem box27679_10_gram71_run : box27679_10_gram70_left.bind (run row27679Orientation.signs 6 0x213032102130327173417531) = box27679_10_gram71_run0 :=
  box27679_10_gram71_run0_eq

private def box27679_10_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram71_run0 0 0 3 4 (156392964869026) false).map Grid.toRows)
private def box27679_10_gram71_left : Option (Grid 12) := box27679_10_gram71_leftRows.map Grid.ofRows
private theorem box27679_10_gram71_left_eq : splitChild? row27679Orientation.signs box27679_10_gram71_run0 0 0 3 4 (156392964869026) false = box27679_10_gram71_left := by decide +kernel

private def box27679_10_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram71_run0 0 0 3 4 (156392964869026) true).map Grid.toRows)
private def box27679_10_gram71_right : Option (Grid 12) := box27679_10_gram71_rightRows.map Grid.ofRows
private theorem box27679_10_gram71_right_eq : splitChild? row27679Orientation.signs box27679_10_gram71_run0 0 0 3 4 (156392964869026) true = box27679_10_gram71_right := by decide +kernel

private def box27679_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram71_left.bind (run row27679Orientation.signs 32 0x543175baa175b54354715341543175bab54354717541534175bab543547175bab543547175bab5435471a397b790b4909740b084b083807390438043704154314031))).map Grid.toRows)
private def box27679_10_gram72_run0 : Option (Grid 12) := box27679_10_gram72_run0Rows.map Grid.ofRows
private theorem box27679_10_gram72_run0_eq : (box27679_10_gram71_left.bind (run row27679Orientation.signs 32 0x543175baa175b54354715341543175bab54354717541534175bab543547175bab543547175bab5435471a397b790b4909740b084b083807390438043704154314031)) = box27679_10_gram72_run0 := by decide +kernel

private def box27679_10_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram72_run0.bind (run row27679Orientation.signs 1 0x5431))).map Grid.toRows)
private def box27679_10_gram72_run32 : Option (Grid 12) := box27679_10_gram72_run32Rows.map Grid.ofRows
private theorem box27679_10_gram72_run32_eq : (box27679_10_gram72_run0.bind (run row27679Orientation.signs 1 0x5431)) = box27679_10_gram72_run32 := by decide +kernel

private theorem box27679_10_gram72_run : box27679_10_gram71_left.bind (run row27679Orientation.signs 33 0x543175baa175b54354715341543175bab54354717541534175bab543547175bab543547175bab5435471a397b790b4909740b084b083807390438043704154314031) = box27679_10_gram72_run32 :=
  run_from_eq row27679Orientation.signs 32 1 0x543175baa175b54354715341543175bab54354717541534175bab543547175bab543547175bab5435471a397b790b4909740b084b083807390438043704154314031 box27679_10_gram72_run0_eq (box27679_10_gram72_run32_eq)

private def box27679_10_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram72_run32 0 0 1 7 (-126471714398818) false).map Grid.toRows)
private def box27679_10_gram72_left : Option (Grid 12) := box27679_10_gram72_leftRows.map Grid.ofRows
private theorem box27679_10_gram72_left_eq : splitChild? row27679Orientation.signs box27679_10_gram72_run32 0 0 1 7 (-126471714398818) false = box27679_10_gram72_left := by decide +kernel

private def box27679_10_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram72_run32 0 0 1 7 (-126471714398818) true).map Grid.toRows)
private def box27679_10_gram72_right : Option (Grid 12) := box27679_10_gram72_rightRows.map Grid.ofRows
private theorem box27679_10_gram72_right_eq : splitChild? row27679Orientation.signs box27679_10_gram72_run32 0 0 1 7 (-126471714398818) true = box27679_10_gram72_right := by decide +kernel

private def box27679_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram72_left.bind (run row27679Orientation.signs 32 0x10a5a175a0b450b4b5a4b0a4b084a174a0545471a4b0b490a47075baa0b9b5a7b0a7b7a5a054b793b083a973a073b543a4715471a051534150415431b490974075bab5a7b3a7a387b7a5a375a175a354b793b0838073b543a172a47154717541734153417041))).map Grid.toRows)
private def box27679_10_gram73_run0 : Option (Grid 12) := box27679_10_gram73_run0Rows.map Grid.ofRows
private theorem box27679_10_gram73_run0_eq : (box27679_10_gram72_left.bind (run row27679Orientation.signs 32 0x10a5a175a0b450b4b5a4b0a4b084a174a0545471a4b0b490a47075baa0b9b5a7b0a7b7a5a054b793b083a973a073b543a4715471a051534150415431b490974075bab5a7b3a7a387b7a5a375a175a354b793b0838073b543a172a47154717541734153417041)) = box27679_10_gram73_run0 := by decide +kernel

private def box27679_10_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram73_run0.bind (run row27679Orientation.signs 19 0x10a5a175a0b450b4b5a4b0a4b084a174a0545471a4b0b490a47075baa0b9b5a7b0a7b7a5a054))).map Grid.toRows)
private def box27679_10_gram73_run32 : Option (Grid 12) := box27679_10_gram73_run32Rows.map Grid.ofRows
private theorem box27679_10_gram73_run32_eq : (box27679_10_gram73_run0.bind (run row27679Orientation.signs 19 0x10a5a175a0b450b4b5a4b0a4b084a174a0545471a4b0b490a47075baa0b9b5a7b0a7b7a5a054)) = box27679_10_gram73_run32 := by decide +kernel

private theorem box27679_10_gram73_run : box27679_10_gram72_left.bind (run row27679Orientation.signs 51 0x10a5a175a0b450b4b5a4b0a4b084a174a0545471a4b0b490a47075baa0b9b5a7b0a7b7a5a054b793b083a973a073b543a4715471a051534150415431b490974075bab5a7b3a7a387b7a5a375a175a354b793b0838073b543a172a47154717541734153417041) = box27679_10_gram73_run32 :=
  run_from_eq row27679Orientation.signs 32 19 0x10a5a175a0b450b4b5a4b0a4b084a174a0545471a4b0b490a47075baa0b9b5a7b0a7b7a5a054b793b083a973a073b543a4715471a051534150415431b490974075bab5a7b3a7a387b7a5a375a175a354b793b0838073b543a172a47154717541734153417041 box27679_10_gram73_run0_eq (box27679_10_gram73_run32_eq)

def box27679_10_gram73 : Tree 12 := .close 51 0x10a5a175a0b450b4b5a4b0a4b084a174a0545471a4b0b490a47075baa0b9b5a7b0a7b7a5a054b793b083a973a073b543a4715471a051534150415431b490974075bab5a7b3a7a387b7a5a375a175a354b793b0838073b543a172a47154717541734153417041
private theorem box27679_10_gram73_checked : box27679_10_gram73.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram72_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram73_run (by decide +kernel)

private def box27679_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram72_right.bind (run row27679Orientation.signs 15 0x85a775baa4715471a071a821b790974075baa387a175b543547173417041))).map Grid.toRows)
private def box27679_10_gram74_run0 : Option (Grid 12) := box27679_10_gram74_run0Rows.map Grid.ofRows
private theorem box27679_10_gram74_run0_eq : (box27679_10_gram72_right.bind (run row27679Orientation.signs 15 0x85a775baa4715471a071a821b790974075baa387a175b543547173417041)) = box27679_10_gram74_run0 := by decide +kernel

private theorem box27679_10_gram74_run : box27679_10_gram72_right.bind (run row27679Orientation.signs 15 0x85a775baa4715471a071a821b790974075baa387a175b543547173417041) = box27679_10_gram74_run0 :=
  box27679_10_gram74_run0_eq

private def box27679_10_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram74_run0 0 0 3 4 (151479796653951) false).map Grid.toRows)
private def box27679_10_gram74_left : Option (Grid 12) := box27679_10_gram74_leftRows.map Grid.ofRows
private theorem box27679_10_gram74_left_eq : splitChild? row27679Orientation.signs box27679_10_gram74_run0 0 0 3 4 (151479796653951) false = box27679_10_gram74_left := by decide +kernel

private def box27679_10_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram74_run0 0 0 3 4 (151479796653951) true).map Grid.toRows)
private def box27679_10_gram74_right : Option (Grid 12) := box27679_10_gram74_rightRows.map Grid.ofRows
private theorem box27679_10_gram74_right_eq : splitChild? row27679Orientation.signs box27679_10_gram74_run0 0 0 3 4 (151479796653951) true = box27679_10_gram74_right := by decide +kernel

private def box27679_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram74_left.bind (run row27679Orientation.signs 32 0xa0b9b0a7b084a054a073a453a971a4715471a9b0b790b4909740843075baa387a087a375a175b084a854a354a054b083a973a4738073b5439143904380437541734153417041504154314031))).map Grid.toRows)
private def box27679_10_gram75_run0 : Option (Grid 12) := box27679_10_gram75_run0Rows.map Grid.ofRows
private theorem box27679_10_gram75_run0_eq : (box27679_10_gram74_left.bind (run row27679Orientation.signs 32 0xa0b9b0a7b084a054a073a453a971a4715471a9b0b790b4909740843075baa387a087a375a175b084a854a354a054b083a973a4738073b5439143904380437541734153417041504154314031)) = box27679_10_gram75_run0 := by decide +kernel

private def box27679_10_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram75_run0.bind (run row27679Orientation.signs 6 0xa0b9b0a7b084a054a073a453))).map Grid.toRows)
private def box27679_10_gram75_run32 : Option (Grid 12) := box27679_10_gram75_run32Rows.map Grid.ofRows
private theorem box27679_10_gram75_run32_eq : (box27679_10_gram75_run0.bind (run row27679Orientation.signs 6 0xa0b9b0a7b084a054a073a453)) = box27679_10_gram75_run32 := by decide +kernel

private theorem box27679_10_gram75_run : box27679_10_gram74_left.bind (run row27679Orientation.signs 38 0xa0b9b0a7b084a054a073a453a971a4715471a9b0b790b4909740843075baa387a087a375a175b084a854a354a054b083a973a4738073b5439143904380437541734153417041504154314031) = box27679_10_gram75_run32 :=
  run_from_eq row27679Orientation.signs 32 6 0xa0b9b0a7b084a054a073a453a971a4715471a9b0b790b4909740843075baa387a087a375a175b084a854a354a054b083a973a4738073b5439143904380437541734153417041504154314031 box27679_10_gram75_run0_eq (box27679_10_gram75_run32_eq)

def box27679_10_gram75 : Tree 12 := .close 38 0xa0b9b0a7b084a054a073a453a971a4715471a9b0b790b4909740843075baa387a087a375a175b084a854a354a054b083a973a4738073b5439143904380437541734153417041504154314031
private theorem box27679_10_gram75_checked : box27679_10_gram75.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram74_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram75_run (by decide +kernel)

private def box27679_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram74_right.bind (run row27679Orientation.signs 32 0xb097b7a5b5a4b0a4a05475415431a4b0b4909740b54075baa0b9b5a7a975a475b054a054b5435043a47154715371705175bab5a7a175b084b54395715471b790b490974075bab384b084b793b083a47384738073b5439143904380437341704150414031))).map Grid.toRows)
private def box27679_10_gram76_run0 : Option (Grid 12) := box27679_10_gram76_run0Rows.map Grid.ofRows
private theorem box27679_10_gram76_run0_eq : (box27679_10_gram74_right.bind (run row27679Orientation.signs 32 0xb097b7a5b5a4b0a4a05475415431a4b0b4909740b54075baa0b9b5a7a975a475b054a054b5435043a47154715371705175bab5a7a175b084b54395715471b790b490974075bab384b084b793b083a47384738073b5439143904380437341704150414031)) = box27679_10_gram76_run0 := by decide +kernel

private def box27679_10_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram76_run0.bind (run row27679Orientation.signs 18 0xb097b7a5b5a4b0a4a05475415431a4b0b4909740b54075baa0b9b5a7a975a475b054a054))).map Grid.toRows)
private def box27679_10_gram76_run32 : Option (Grid 12) := box27679_10_gram76_run32Rows.map Grid.ofRows
private theorem box27679_10_gram76_run32_eq : (box27679_10_gram76_run0.bind (run row27679Orientation.signs 18 0xb097b7a5b5a4b0a4a05475415431a4b0b4909740b54075baa0b9b5a7a975a475b054a054)) = box27679_10_gram76_run32 := by decide +kernel

private theorem box27679_10_gram76_run : box27679_10_gram74_right.bind (run row27679Orientation.signs 50 0xb097b7a5b5a4b0a4a05475415431a4b0b4909740b54075baa0b9b5a7a975a475b054a054b5435043a47154715371705175bab5a7a175b084b54395715471b790b490974075bab384b084b793b083a47384738073b5439143904380437341704150414031) = box27679_10_gram76_run32 :=
  run_from_eq row27679Orientation.signs 32 18 0xb097b7a5b5a4b0a4a05475415431a4b0b4909740b54075baa0b9b5a7a975a475b054a054b5435043a47154715371705175bab5a7a175b084b54395715471b790b490974075bab384b084b793b083a47384738073b5439143904380437341704150414031 box27679_10_gram76_run0_eq (box27679_10_gram76_run32_eq)

def box27679_10_gram76 : Tree 12 := .close 50 0xb097b7a5b5a4b0a4a05475415431a4b0b4909740b54075baa0b9b5a7a975a475b054a054b5435043a47154715371705175bab5a7a175b084b54395715471b790b490974075bab384b084b793b083a47384738073b5439143904380437341704150414031
private theorem box27679_10_gram76_checked : box27679_10_gram76.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram74_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram76_run (by decide +kernel)

def box27679_10_gram74 : Tree 12 := .split 15 0x85a775baa4715471a071a821b790974075baa387a175b543547173417041 3 4 (151479796653951) box27679_10_gram75 box27679_10_gram76
private theorem box27679_10_gram74_checked : box27679_10_gram74.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram72_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram74_run box27679_10_gram74_left_eq box27679_10_gram74_right_eq box27679_10_gram75_checked box27679_10_gram76_checked

def box27679_10_gram72 : Tree 12 := .split 33 0x543175baa175b54354715341543175bab54354717541534175bab543547175bab543547175bab5435471a397b790b4909740b084b083807390438043704154314031 1 7 (-126471714398818) box27679_10_gram73 box27679_10_gram74
private theorem box27679_10_gram72_checked : box27679_10_gram72.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram71_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram72_run box27679_10_gram72_left_eq box27679_10_gram72_right_eq box27679_10_gram73_checked box27679_10_gram74_checked

private def box27679_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram71_right.bind (run row27679Orientation.signs 32 0x75ba85a7b084a8545431b790b490b54075ba85a7a475b084a8545471537150415431b790b49075bab54085a7a475b084a8545471537150415431b790b49075ba85a7a475b08454715371b54075ba5041b790b490b540b08454715041b49075bab0845471b790b490b54075bab084b54354715041b790b49075bab084b5435471b790b49075baa897a397b084b083a473b5435471b790b490984097409140a387b384b084b0838473807391439043804370437341704154314031))).map Grid.toRows)
private def box27679_10_gram77_run0 : Option (Grid 12) := box27679_10_gram77_run0Rows.map Grid.ofRows
private theorem box27679_10_gram77_run0_eq : (box27679_10_gram71_right.bind (run row27679Orientation.signs 32 0x75ba85a7b084a8545431b790b490b54075ba85a7a475b084a8545471537150415431b790b49075bab54085a7a475b084a8545471537150415431b790b49075ba85a7a475b08454715371b54075ba5041b790b490b540b08454715041b49075bab0845471b790b490b54075bab084b54354715041b790b49075bab084b5435471b790b49075baa897a397b084b083a473b5435471b790b490984097409140a387b384b084b0838473807391439043804370437341704154314031)) = box27679_10_gram77_run0 := by decide +kernel

private def box27679_10_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram77_run0.bind (run row27679Orientation.signs 32 0x75ba85a7b084a8545431b790b490b54075ba85a7a475b084a8545471537150415431b790b49075bab54085a7a475b084a8545471537150415431b790b49075ba85a7a475b08454715371b54075ba5041b790b490b540b08454715041b49075bab0845471b790b490b54075bab084b54354715041b790b49075ba))).map Grid.toRows)
private def box27679_10_gram77_run32 : Option (Grid 12) := box27679_10_gram77_run32Rows.map Grid.ofRows
private theorem box27679_10_gram77_run32_eq : (box27679_10_gram77_run0.bind (run row27679Orientation.signs 32 0x75ba85a7b084a8545431b790b490b54075ba85a7a475b084a8545471537150415431b790b49075bab54085a7a475b084a8545471537150415431b790b49075ba85a7a475b08454715371b54075ba5041b790b490b540b08454715041b49075bab0845471b790b490b54075bab084b54354715041b790b49075ba)) = box27679_10_gram77_run32 := by decide +kernel

private def box27679_10_gram77_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram77_run32.bind (run row27679Orientation.signs 29 0x75ba85a7b084a8545431b790b490b54075ba85a7a475b084a8545471537150415431b790b49075bab54085a7a475b084a8545471537150415431))).map Grid.toRows)
private def box27679_10_gram77_run64 : Option (Grid 12) := box27679_10_gram77_run64Rows.map Grid.ofRows
private theorem box27679_10_gram77_run64_eq : (box27679_10_gram77_run32.bind (run row27679Orientation.signs 29 0x75ba85a7b084a8545431b790b490b54075ba85a7a475b084a8545471537150415431b790b49075bab54085a7a475b084a8545471537150415431)) = box27679_10_gram77_run64 := by decide +kernel

private theorem box27679_10_gram77_run : box27679_10_gram71_right.bind (run row27679Orientation.signs 93 0x75ba85a7b084a8545431b790b490b54075ba85a7a475b084a8545471537150415431b790b49075bab54085a7a475b084a8545471537150415431b790b49075ba85a7a475b08454715371b54075ba5041b790b490b540b08454715041b49075bab0845471b790b490b54075bab084b54354715041b790b49075bab084b5435471b790b49075baa897a397b084b083a473b5435471b790b490984097409140a387b384b084b0838473807391439043804370437341704154314031) = box27679_10_gram77_run64 :=
  run_from_eq row27679Orientation.signs 32 61 0x75ba85a7b084a8545431b790b490b54075ba85a7a475b084a8545471537150415431b790b49075bab54085a7a475b084a8545471537150415431b790b49075ba85a7a475b08454715371b54075ba5041b790b490b540b08454715041b49075bab0845471b790b490b54075bab084b54354715041b790b49075bab084b5435471b790b49075baa897a397b084b083a473b5435471b790b490984097409140a387b384b084b0838473807391439043804370437341704154314031 box27679_10_gram77_run0_eq (run_from_eq row27679Orientation.signs 32 29 0x75ba85a7b084a8545431b790b490b54075ba85a7a475b084a8545471537150415431b790b49075bab54085a7a475b084a8545471537150415431b790b49075ba85a7a475b08454715371b54075ba5041b790b490b540b08454715041b49075bab0845471b790b490b54075bab084b54354715041b790b49075ba box27679_10_gram77_run32_eq (box27679_10_gram77_run64_eq))

private def box27679_10_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram77_run64 0 0 1 7 (-126471714398818) false).map Grid.toRows)
private def box27679_10_gram77_left : Option (Grid 12) := box27679_10_gram77_leftRows.map Grid.ofRows
private theorem box27679_10_gram77_left_eq : splitChild? row27679Orientation.signs box27679_10_gram77_run64 0 0 1 7 (-126471714398818) false = box27679_10_gram77_left := by decide +kernel

private def box27679_10_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram77_run64 0 0 1 7 (-126471714398818) true).map Grid.toRows)
private def box27679_10_gram77_right : Option (Grid 12) := box27679_10_gram77_rightRows.map Grid.ofRows
private theorem box27679_10_gram77_right_eq : splitChild? row27679Orientation.signs box27679_10_gram77_run64 0 0 1 7 (-126471714398818) true = box27679_10_gram77_right := by decide +kernel

private def box27679_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram77_left.bind (run row27679Orientation.signs 20 0xb0a4b084a0548073a4717031a4b0b490a175b084a0548473a0738073507354715371734175317031))).map Grid.toRows)
private def box27679_10_gram78_run0 : Option (Grid 12) := box27679_10_gram78_run0Rows.map Grid.ofRows
private theorem box27679_10_gram78_run0_eq : (box27679_10_gram77_left.bind (run row27679Orientation.signs 20 0xb0a4b084a0548073a4717031a4b0b490a175b084a0548473a0738073507354715371734175317031)) = box27679_10_gram78_run0 := by decide +kernel

private theorem box27679_10_gram78_run : box27679_10_gram77_left.bind (run row27679Orientation.signs 20 0xb0a4b084a0548073a4717031a4b0b490a175b084a0548473a0738073507354715371734175317031) = box27679_10_gram78_run0 :=
  box27679_10_gram78_run0_eq

def box27679_10_gram78 : Tree 12 := .close 20 0xb0a4b084a0548073a4717031a4b0b490a175b084a0548473a0738073507354715371734175317031
private theorem box27679_10_gram78_checked : box27679_10_gram78.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram77_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram78_run (by decide +kernel)

private def box27679_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram77_right.bind (run row27679Orientation.signs 32 0x75b4b5a4a493b783547173515431a9b0b49075baa0b9b0a9b3a753a7a387b7a5a475a375a8b4b5a4b584b084b754a054a9735471537154315031a9b0a4b0b4909740b54075baa3b9a0b9b5a7b7a5a475a37585b4b0a4b084b054a054a971a47154715371705154315031a9b0a4b0b790b4909740b54075baa0b9b5a7b7a5a175b084b054a054a971a47154715371705154315031a9b0a4b0b490b54075bab5a7b7a5a175b084a054a0735073a971a471547153715431a4b0b790b4909740b54075bab5a7b7a5a375a175b084a054a473a0738073a47154715371543170315031b790b4909740b54075bab5a7a387a175b584b084a354a054b78384738073507354715371734170417031b790b490))).map Grid.toRows)
private def box27679_10_gram79_run0 : Option (Grid 12) := box27679_10_gram79_run0Rows.map Grid.ofRows
private theorem box27679_10_gram79_run0_eq : (box27679_10_gram77_right.bind (run row27679Orientation.signs 32 0x75b4b5a4a493b783547173515431a9b0b49075baa0b9b0a9b3a753a7a387b7a5a475a375a8b4b5a4b584b084b754a054a9735471537154315031a9b0a4b0b4909740b54075baa3b9a0b9b5a7b7a5a475a37585b4b0a4b084b054a054a971a47154715371705154315031a9b0a4b0b790b4909740b54075baa0b9b5a7b7a5a175b084b054a054a971a47154715371705154315031a9b0a4b0b490b54075bab5a7b7a5a175b084a054a0735073a971a471547153715431a4b0b790b4909740b54075bab5a7b7a5a375a175b084a054a473a0738073a47154715371543170315031b790b4909740b54075bab5a7a387a175b584b084a354a054b78384738073507354715371734170417031b790b490)) = box27679_10_gram79_run0 := by decide +kernel

private def box27679_10_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram79_run0.bind (run row27679Orientation.signs 32 0x75b4b5a4a493b783547173515431a9b0b49075baa0b9b0a9b3a753a7a387b7a5a475a375a8b4b5a4b584b084b754a054a9735471537154315031a9b0a4b0b4909740b54075baa3b9a0b9b5a7b7a5a475a37585b4b0a4b084b054a054a971a47154715371705154315031a9b0a4b0b790b4909740b54075baa0b9b5a7b7a5a175b084b054a054a971a47154715371705154315031a9b0a4b0b490b54075bab5a7b7a5a175b084a054a0735073a971a471547153715431a4b0b790b4909740b54075bab5a7b7a5a375a175b084a054))).map Grid.toRows)
private def box27679_10_gram79_run32 : Option (Grid 12) := box27679_10_gram79_run32Rows.map Grid.ofRows
private theorem box27679_10_gram79_run32_eq : (box27679_10_gram79_run0.bind (run row27679Orientation.signs 32 0x75b4b5a4a493b783547173515431a9b0b49075baa0b9b0a9b3a753a7a387b7a5a475a375a8b4b5a4b584b084b754a054a9735471537154315031a9b0a4b0b4909740b54075baa3b9a0b9b5a7b7a5a475a37585b4b0a4b084b054a054a971a47154715371705154315031a9b0a4b0b790b4909740b54075baa0b9b5a7b7a5a175b084b054a054a971a47154715371705154315031a9b0a4b0b490b54075bab5a7b7a5a175b084a054a0735073a971a471547153715431a4b0b790b4909740b54075bab5a7b7a5a375a175b084a054)) = box27679_10_gram79_run32 := by decide +kernel

private def box27679_10_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram79_run32.bind (run row27679Orientation.signs 32 0x75b4b5a4a493b783547173515431a9b0b49075baa0b9b0a9b3a753a7a387b7a5a475a375a8b4b5a4b584b084b754a054a9735471537154315031a9b0a4b0b4909740b54075baa3b9a0b9b5a7b7a5a475a37585b4b0a4b084b054a054a971a47154715371705154315031a9b0a4b0b790b4909740b54075baa0b9b5a7b7a5a175b084b054a054a971a47154715371))).map Grid.toRows)
private def box27679_10_gram79_run64 : Option (Grid 12) := box27679_10_gram79_run64Rows.map Grid.ofRows
private theorem box27679_10_gram79_run64_eq : (box27679_10_gram79_run32.bind (run row27679Orientation.signs 32 0x75b4b5a4a493b783547173515431a9b0b49075baa0b9b0a9b3a753a7a387b7a5a475a375a8b4b5a4b584b084b754a054a9735471537154315031a9b0a4b0b4909740b54075baa3b9a0b9b5a7b7a5a475a37585b4b0a4b084b054a054a971a47154715371705154315031a9b0a4b0b790b4909740b54075baa0b9b5a7b7a5a175b084b054a054a971a47154715371)) = box27679_10_gram79_run64 := by decide +kernel

private def box27679_10_gram79_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram79_run64.bind (run row27679Orientation.signs 32 0x75b4b5a4a493b783547173515431a9b0b49075baa0b9b0a9b3a753a7a387b7a5a475a375a8b4b5a4b584b084b754a054a9735471537154315031a9b0a4b0b4909740b54075baa3b9a0b9b5a7b7a5))).map Grid.toRows)
private def box27679_10_gram79_run96 : Option (Grid 12) := box27679_10_gram79_run96Rows.map Grid.ofRows
private theorem box27679_10_gram79_run96_eq : (box27679_10_gram79_run64.bind (run row27679Orientation.signs 32 0x75b4b5a4a493b783547173515431a9b0b49075baa0b9b0a9b3a753a7a387b7a5a475a375a8b4b5a4b584b084b754a054a9735471537154315031a9b0a4b0b4909740b54075baa3b9a0b9b5a7b7a5)) = box27679_10_gram79_run96 := by decide +kernel

private def box27679_10_gram79_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram79_run96.bind (run row27679Orientation.signs 7 0x75b4b5a4a493b783547173515431))).map Grid.toRows)
private def box27679_10_gram79_run128 : Option (Grid 12) := box27679_10_gram79_run128Rows.map Grid.ofRows
private theorem box27679_10_gram79_run128_eq : (box27679_10_gram79_run96.bind (run row27679Orientation.signs 7 0x75b4b5a4a493b783547173515431)) = box27679_10_gram79_run128 := by decide +kernel

private theorem box27679_10_gram79_run : box27679_10_gram77_right.bind (run row27679Orientation.signs 135 0x75b4b5a4a493b783547173515431a9b0b49075baa0b9b0a9b3a753a7a387b7a5a475a375a8b4b5a4b584b084b754a054a9735471537154315031a9b0a4b0b4909740b54075baa3b9a0b9b5a7b7a5a475a37585b4b0a4b084b054a054a971a47154715371705154315031a9b0a4b0b790b4909740b54075baa0b9b5a7b7a5a175b084b054a054a971a47154715371705154315031a9b0a4b0b490b54075bab5a7b7a5a175b084a054a0735073a971a471547153715431a4b0b790b4909740b54075bab5a7b7a5a375a175b084a054a473a0738073a47154715371543170315031b790b4909740b54075bab5a7a387a175b584b084a354a054b78384738073507354715371734170417031b790b490) = box27679_10_gram79_run128 :=
  run_from_eq row27679Orientation.signs 32 103 0x75b4b5a4a493b783547173515431a9b0b49075baa0b9b0a9b3a753a7a387b7a5a475a375a8b4b5a4b584b084b754a054a9735471537154315031a9b0a4b0b4909740b54075baa3b9a0b9b5a7b7a5a475a37585b4b0a4b084b054a054a971a47154715371705154315031a9b0a4b0b790b4909740b54075baa0b9b5a7b7a5a175b084b054a054a971a47154715371705154315031a9b0a4b0b490b54075bab5a7b7a5a175b084a054a0735073a971a471547153715431a4b0b790b4909740b54075bab5a7b7a5a375a175b084a054a473a0738073a47154715371543170315031b790b4909740b54075bab5a7a387a175b584b084a354a054b78384738073507354715371734170417031b790b490 box27679_10_gram79_run0_eq (run_from_eq row27679Orientation.signs 32 71 0x75b4b5a4a493b783547173515431a9b0b49075baa0b9b0a9b3a753a7a387b7a5a475a375a8b4b5a4b584b084b754a054a9735471537154315031a9b0a4b0b4909740b54075baa3b9a0b9b5a7b7a5a475a37585b4b0a4b084b054a054a971a47154715371705154315031a9b0a4b0b790b4909740b54075baa0b9b5a7b7a5a175b084b054a054a971a47154715371705154315031a9b0a4b0b490b54075bab5a7b7a5a175b084a054a0735073a971a471547153715431a4b0b790b4909740b54075bab5a7b7a5a375a175b084a054 box27679_10_gram79_run32_eq (run_from_eq row27679Orientation.signs 32 39 0x75b4b5a4a493b783547173515431a9b0b49075baa0b9b0a9b3a753a7a387b7a5a475a375a8b4b5a4b584b084b754a054a9735471537154315031a9b0a4b0b4909740b54075baa3b9a0b9b5a7b7a5a475a37585b4b0a4b084b054a054a971a47154715371705154315031a9b0a4b0b790b4909740b54075baa0b9b5a7b7a5a175b084b054a054a971a47154715371 box27679_10_gram79_run64_eq (run_from_eq row27679Orientation.signs 32 7 0x75b4b5a4a493b783547173515431a9b0b49075baa0b9b0a9b3a753a7a387b7a5a475a375a8b4b5a4b584b084b754a054a9735471537154315031a9b0a4b0b4909740b54075baa3b9a0b9b5a7b7a5 box27679_10_gram79_run96_eq (box27679_10_gram79_run128_eq))))

def box27679_10_gram79 : Tree 12 := .close 135 0x75b4b5a4a493b783547173515431a9b0b49075baa0b9b0a9b3a753a7a387b7a5a475a375a8b4b5a4b584b084b754a054a9735471537154315031a9b0a4b0b4909740b54075baa3b9a0b9b5a7b7a5a475a37585b4b0a4b084b054a054a971a47154715371705154315031a9b0a4b0b790b4909740b54075baa0b9b5a7b7a5a175b084b054a054a971a47154715371705154315031a9b0a4b0b490b54075bab5a7b7a5a175b084a054a0735073a971a471547153715431a4b0b790b4909740b54075bab5a7b7a5a375a175b084a054a473a0738073a47154715371543170315031b790b4909740b54075bab5a7a387a175b584b084a354a054b78384738073507354715371734170417031b790b490
private theorem box27679_10_gram79_checked : box27679_10_gram79.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram77_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram79_run (by decide +kernel)

def box27679_10_gram77 : Tree 12 := .split 93 0x75ba85a7b084a8545431b790b490b54075ba85a7a475b084a8545471537150415431b790b49075bab54085a7a475b084a8545471537150415431b790b49075ba85a7a475b08454715371b54075ba5041b790b490b540b08454715041b49075bab0845471b790b490b54075bab084b54354715041b790b49075bab084b5435471b790b49075baa897a397b084b083a473b5435471b790b490984097409140a387b384b084b0838473807391439043804370437341704154314031 1 7 (-126471714398818) box27679_10_gram78 box27679_10_gram79
private theorem box27679_10_gram77_checked : box27679_10_gram77.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram71_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram77_run box27679_10_gram77_left_eq box27679_10_gram77_right_eq box27679_10_gram78_checked box27679_10_gram79_checked

def box27679_10_gram71 : Tree 12 := .split 6 0x213032102130327173417531 3 4 (156392964869026) box27679_10_gram72 box27679_10_gram77
theorem box27679_10_gram71_checked : box27679_10_gram71.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram70_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram71_run box27679_10_gram71_left_eq box27679_10_gram71_right_eq box27679_10_gram72_checked box27679_10_gram77_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
