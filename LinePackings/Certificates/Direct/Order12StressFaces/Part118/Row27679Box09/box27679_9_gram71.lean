module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.Bounds

/-! # Gram checks for row 27679 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram70_left.bind (run row27679Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27679_9_gram71_run0 : Option (Grid 12) := box27679_9_gram71_run0Rows.map Grid.ofRows
private theorem box27679_9_gram71_run0_eq : (box27679_9_gram70_left.bind (run row27679Orientation.signs 1 0x7531)) = box27679_9_gram71_run0 := by decide +kernel

private theorem box27679_9_gram71_run : box27679_9_gram70_left.bind (run row27679Orientation.signs 1 0x7531) = box27679_9_gram71_run0 :=
  box27679_9_gram71_run0_eq

private def box27679_9_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram71_run0 0 0 3 4 (156774339299916) false).map Grid.toRows)
private def box27679_9_gram71_left : Option (Grid 12) := box27679_9_gram71_leftRows.map Grid.ofRows
private theorem box27679_9_gram71_left_eq : splitChild? row27679Orientation.signs box27679_9_gram71_run0 0 0 3 4 (156774339299916) false = box27679_9_gram71_left := by decide +kernel

private def box27679_9_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram71_run0 0 0 3 4 (156774339299916) true).map Grid.toRows)
private def box27679_9_gram71_right : Option (Grid 12) := box27679_9_gram71_rightRows.map Grid.ofRows
private theorem box27679_9_gram71_right_eq : splitChild? row27679Orientation.signs box27679_9_gram71_run0 0 0 3 4 (156774339299916) true = box27679_9_gram71_right := by decide +kernel

private def box27679_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram71_left.bind (run row27679Orientation.signs 25 0x543175ba5341a175b543547175bab543547175baa397b5435471b790b4909740b084b0839143904380437541704154314031))).map Grid.toRows)
private def box27679_9_gram72_run0 : Option (Grid 12) := box27679_9_gram72_run0Rows.map Grid.ofRows
private theorem box27679_9_gram72_run0_eq : (box27679_9_gram71_left.bind (run row27679Orientation.signs 25 0x543175ba5341a175b543547175bab543547175baa397b5435471b790b4909740b084b0839143904380437541704154314031)) = box27679_9_gram72_run0 := by decide +kernel

private theorem box27679_9_gram72_run : box27679_9_gram71_left.bind (run row27679Orientation.signs 25 0x543175ba5341a175b543547175bab543547175baa397b5435471b790b4909740b084b0839143904380437541704154314031) = box27679_9_gram72_run0 :=
  box27679_9_gram72_run0_eq

private def box27679_9_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram72_run0 0 0 1 7 (-127525491747535) false).map Grid.toRows)
private def box27679_9_gram72_left : Option (Grid 12) := box27679_9_gram72_leftRows.map Grid.ofRows
private theorem box27679_9_gram72_left_eq : splitChild? row27679Orientation.signs box27679_9_gram72_run0 0 0 1 7 (-127525491747535) false = box27679_9_gram72_left := by decide +kernel

private def box27679_9_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram72_run0 0 0 1 7 (-127525491747535) true).map Grid.toRows)
private def box27679_9_gram72_right : Option (Grid 12) := box27679_9_gram72_rightRows.map Grid.ofRows
private theorem box27679_9_gram72_right_eq : splitChild? row27679Orientation.signs box27679_9_gram72_run0 0 0 1 7 (-127525491747535) true = box27679_9_gram72_right := by decide +kernel

private def box27679_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram72_left.bind (run row27679Orientation.signs 32 0xa174a4b0b490a0b9b0a7a175a054b793b083a973a073a971a4715471705175415431974075bab3a7a387a375a175a354a054b7938073b543a471547153717541734170415041))).map Grid.toRows)
private def box27679_9_gram73_run0 : Option (Grid 12) := box27679_9_gram73_run0Rows.map Grid.ofRows
private theorem box27679_9_gram73_run0_eq : (box27679_9_gram72_left.bind (run row27679Orientation.signs 32 0xa174a4b0b490a0b9b0a7a175a054b793b083a973a073a971a4715471705175415431974075bab3a7a387a375a175a354a054b7938073b543a471547153717541734170415041)) = box27679_9_gram73_run0 := by decide +kernel

private def box27679_9_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram73_run0.bind (run row27679Orientation.signs 3 0xa174a4b0b490))).map Grid.toRows)
private def box27679_9_gram73_run32 : Option (Grid 12) := box27679_9_gram73_run32Rows.map Grid.ofRows
private theorem box27679_9_gram73_run32_eq : (box27679_9_gram73_run0.bind (run row27679Orientation.signs 3 0xa174a4b0b490)) = box27679_9_gram73_run32 := by decide +kernel

private theorem box27679_9_gram73_run : box27679_9_gram72_left.bind (run row27679Orientation.signs 35 0xa174a4b0b490a0b9b0a7a175a054b793b083a973a073a971a4715471705175415431974075bab3a7a387a375a175a354a054b7938073b543a471547153717541734170415041) = box27679_9_gram73_run32 :=
  run_from_eq row27679Orientation.signs 32 3 0xa174a4b0b490a0b9b0a7a175a054b793b083a973a073a971a4715471705175415431974075bab3a7a387a375a175a354a054b7938073b543a471547153717541734170415041 box27679_9_gram73_run0_eq (box27679_9_gram73_run32_eq)

def box27679_9_gram73 : Tree 12 := .close 35 0xa174a4b0b490a0b9b0a7a175a054b793b083a973a073a971a4715471705175415431974075bab3a7a387a375a175a354a054b7938073b543a471547153717541734170415041
private theorem box27679_9_gram73_checked : box27679_9_gram73.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram72_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram73_run (by decide +kernel)

private def box27679_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram72_right.bind (run row27679Orientation.signs 29 0x85a75471a375a1757541543175baa387a854a354b543a47154715341a821b790b4909740213075ba85a7a175b0838073b5435471327173417041))).map Grid.toRows)
private def box27679_9_gram74_run0 : Option (Grid 12) := box27679_9_gram74_run0Rows.map Grid.ofRows
private theorem box27679_9_gram74_run0_eq : (box27679_9_gram72_right.bind (run row27679Orientation.signs 29 0x85a75471a375a1757541543175baa387a854a354b543a47154715341a821b790b4909740213075ba85a7a175b0838073b5435471327173417041)) = box27679_9_gram74_run0 := by decide +kernel

private theorem box27679_9_gram74_run : box27679_9_gram72_right.bind (run row27679Orientation.signs 29 0x85a75471a375a1757541543175baa387a854a354b543a47154715341a821b790b4909740213075ba85a7a175b0838073b5435471327173417041) = box27679_9_gram74_run0 :=
  box27679_9_gram74_run0_eq

private def box27679_9_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram74_run0 0 0 3 4 (151809042441708) false).map Grid.toRows)
private def box27679_9_gram74_left : Option (Grid 12) := box27679_9_gram74_leftRows.map Grid.ofRows
private theorem box27679_9_gram74_left_eq : splitChild? row27679Orientation.signs box27679_9_gram74_run0 0 0 3 4 (151809042441708) false = box27679_9_gram74_left := by decide +kernel

private def box27679_9_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram74_run0 0 0 3 4 (151809042441708) true).map Grid.toRows)
private def box27679_9_gram74_right : Option (Grid 12) := box27679_9_gram74_rightRows.map Grid.ofRows
private theorem box27679_9_gram74_right_eq : splitChild? row27679Orientation.signs box27679_9_gram74_run0 0 0 3 4 (151809042441708) true = box27679_9_gram74_right := by decide +kernel

private def box27679_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram74_left.bind (run row27679Orientation.signs 32 0x40a5a475a0b4b0a4b084507475a3a073b091a4715471a4b0b490843075baa1b8b1a7a387a087b7a5a375a175b084a854a054b793b1938193a473a07380739843b543914390438043754173417041504154314031))).map Grid.toRows)
private def box27679_9_gram75_run0 : Option (Grid 12) := box27679_9_gram75_run0Rows.map Grid.ofRows
private theorem box27679_9_gram75_run0_eq : (box27679_9_gram74_left.bind (run row27679Orientation.signs 32 0x40a5a475a0b4b0a4b084507475a3a073b091a4715471a4b0b490843075baa1b8b1a7a387a087b7a5a375a175b084a854a054b793b1938193a473a07380739843b543914390438043754173417041504154314031)) = box27679_9_gram75_run0 := by decide +kernel

private def box27679_9_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram75_run0.bind (run row27679Orientation.signs 10 0x40a5a475a0b4b0a4b084507475a3a073b091a471))).map Grid.toRows)
private def box27679_9_gram75_run32 : Option (Grid 12) := box27679_9_gram75_run32Rows.map Grid.ofRows
private theorem box27679_9_gram75_run32_eq : (box27679_9_gram75_run0.bind (run row27679Orientation.signs 10 0x40a5a475a0b4b0a4b084507475a3a073b091a471)) = box27679_9_gram75_run32 := by decide +kernel

private theorem box27679_9_gram75_run : box27679_9_gram74_left.bind (run row27679Orientation.signs 42 0x40a5a475a0b4b0a4b084507475a3a073b091a4715471a4b0b490843075baa1b8b1a7a387a087b7a5a375a175b084a854a054b793b1938193a473a07380739843b543914390438043754173417041504154314031) = box27679_9_gram75_run32 :=
  run_from_eq row27679Orientation.signs 32 10 0x40a5a475a0b4b0a4b084507475a3a073b091a4715471a4b0b490843075baa1b8b1a7a387a087b7a5a375a175b084a854a054b793b1938193a473a07380739843b543914390438043754173417041504154314031 box27679_9_gram75_run0_eq (box27679_9_gram75_run32_eq)

def box27679_9_gram75 : Tree 12 := .close 42 0x40a5a475a0b4b0a4b084507475a3a073b091a4715471a4b0b490843075baa1b8b1a7a387a087b7a5a375a175b084a854a054b793b1938193a473a07380739843b543914390438043754173417041504154314031
private theorem box27679_9_gram75_checked : box27679_9_gram75.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram74_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram75_run (by decide +kernel)

private def box27679_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram74_right.bind (run row27679Orientation.signs 32 0xa971a9b0a190974071baa0b9b0a9a197b7a5a975a175b084a0549571a47154717051a9b0a4b0b790b49075baa0b9b5a7b0a7b7a5a175b084a054a473a173a073b543a971a4715471b790b490974075baa387b384b084a854a054b793b193b083a4738473a1738073b5439143904380437341704150414031))).map Grid.toRows)
private def box27679_9_gram76_run0 : Option (Grid 12) := box27679_9_gram76_run0Rows.map Grid.ofRows
private theorem box27679_9_gram76_run0_eq : (box27679_9_gram74_right.bind (run row27679Orientation.signs 32 0xa971a9b0a190974071baa0b9b0a9a197b7a5a975a175b084a0549571a47154717051a9b0a4b0b790b49075baa0b9b5a7b0a7b7a5a175b084a054a473a173a073b543a971a4715471b790b490974075baa387b384b084a854a054b793b193b083a4738473a1738073b5439143904380437341704150414031)) = box27679_9_gram76_run0 := by decide +kernel

private def box27679_9_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram76_run0.bind (run row27679Orientation.signs 28 0xa971a9b0a190974071baa0b9b0a9a197b7a5a975a175b084a0549571a47154717051a9b0a4b0b790b49075baa0b9b5a7b0a7b7a5a175b084))).map Grid.toRows)
private def box27679_9_gram76_run32 : Option (Grid 12) := box27679_9_gram76_run32Rows.map Grid.ofRows
private theorem box27679_9_gram76_run32_eq : (box27679_9_gram76_run0.bind (run row27679Orientation.signs 28 0xa971a9b0a190974071baa0b9b0a9a197b7a5a975a175b084a0549571a47154717051a9b0a4b0b790b49075baa0b9b5a7b0a7b7a5a175b084)) = box27679_9_gram76_run32 := by decide +kernel

private theorem box27679_9_gram76_run : box27679_9_gram74_right.bind (run row27679Orientation.signs 60 0xa971a9b0a190974071baa0b9b0a9a197b7a5a975a175b084a0549571a47154717051a9b0a4b0b790b49075baa0b9b5a7b0a7b7a5a175b084a054a473a173a073b543a971a4715471b790b490974075baa387b384b084a854a054b793b193b083a4738473a1738073b5439143904380437341704150414031) = box27679_9_gram76_run32 :=
  run_from_eq row27679Orientation.signs 32 28 0xa971a9b0a190974071baa0b9b0a9a197b7a5a975a175b084a0549571a47154717051a9b0a4b0b790b49075baa0b9b5a7b0a7b7a5a175b084a054a473a173a073b543a971a4715471b790b490974075baa387b384b084a854a054b793b193b083a4738473a1738073b5439143904380437341704150414031 box27679_9_gram76_run0_eq (box27679_9_gram76_run32_eq)

def box27679_9_gram76 : Tree 12 := .close 60 0xa971a9b0a190974071baa0b9b0a9a197b7a5a975a175b084a0549571a47154717051a9b0a4b0b790b49075baa0b9b5a7b0a7b7a5a175b084a054a473a173a073b543a971a4715471b790b490974075baa387b384b084a854a054b793b193b083a4738473a1738073b5439143904380437341704150414031
private theorem box27679_9_gram76_checked : box27679_9_gram76.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram74_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram76_run (by decide +kernel)

def box27679_9_gram74 : Tree 12 := .split 29 0x85a75471a375a1757541543175baa387a854a354b543a47154715341a821b790b4909740213075ba85a7a175b0838073b5435471327173417041 3 4 (151809042441708) box27679_9_gram75 box27679_9_gram76
private theorem box27679_9_gram74_checked : box27679_9_gram74.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram72_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram74_run box27679_9_gram74_left_eq box27679_9_gram74_right_eq box27679_9_gram75_checked box27679_9_gram76_checked

def box27679_9_gram72 : Tree 12 := .split 25 0x543175ba5341a175b543547175bab543547175baa397b5435471b790b4909740b084b0839143904380437541704154314031 1 7 (-127525491747535) box27679_9_gram73 box27679_9_gram74
private theorem box27679_9_gram72_checked : box27679_9_gram72.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram71_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram72_run box27679_9_gram72_left_eq box27679_9_gram72_right_eq box27679_9_gram73_checked box27679_9_gram74_checked

private def box27679_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram71_right.bind (run row27679Orientation.signs 32 0x75baa4b8b5a785a7b7a5a475a375b084a054b083a873547153715431b790b490b54075bab5a7b3a7b7a5a375b084b083547153715041b790b490b54075bab5a7b3a7b7a5a375b083b490b54075bab5a7b3a7b7a5a375b084547153715041b490b54075bab5a7a35454715041b54075baa475b08454715041b54075ba54715041b490b54075ba54715041b54075bab08454715041b790b490b54075bab0845073b5435471b790b49075baa397b084b193b083b5435471b790b4909740a387b384b084b0838473807391439043804370437341704154314031))).map Grid.toRows)
private def box27679_9_gram77_run0 : Option (Grid 12) := box27679_9_gram77_run0Rows.map Grid.ofRows
private theorem box27679_9_gram77_run0_eq : (box27679_9_gram71_right.bind (run row27679Orientation.signs 32 0x75baa4b8b5a785a7b7a5a475a375b084a054b083a873547153715431b790b490b54075bab5a7b3a7b7a5a375b084b083547153715041b790b490b54075bab5a7b3a7b7a5a375b083b490b54075bab5a7b3a7b7a5a375b084547153715041b490b54075bab5a7a35454715041b54075baa475b08454715041b54075ba54715041b490b54075ba54715041b54075bab08454715041b790b490b54075bab0845073b5435471b790b49075baa397b084b193b083b5435471b790b4909740a387b384b084b0838473807391439043804370437341704154314031)) = box27679_9_gram77_run0 := by decide +kernel

private def box27679_9_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram77_run0.bind (run row27679Orientation.signs 32 0x75baa4b8b5a785a7b7a5a475a375b084a054b083a873547153715431b790b490b54075bab5a7b3a7b7a5a375b084b083547153715041b790b490b54075bab5a7b3a7b7a5a375b083b490b54075bab5a7b3a7b7a5a375b084547153715041b490b54075bab5a7a35454715041b54075baa475b08454715041b54075ba54715041b490b54075ba54715041b54075bab08454715041b790b490))).map Grid.toRows)
private def box27679_9_gram77_run32 : Option (Grid 12) := box27679_9_gram77_run32Rows.map Grid.ofRows
private theorem box27679_9_gram77_run32_eq : (box27679_9_gram77_run0.bind (run row27679Orientation.signs 32 0x75baa4b8b5a785a7b7a5a475a375b084a054b083a873547153715431b790b490b54075bab5a7b3a7b7a5a375b084b083547153715041b790b490b54075bab5a7b3a7b7a5a375b083b490b54075bab5a7b3a7b7a5a375b084547153715041b490b54075bab5a7a35454715041b54075baa475b08454715041b54075ba54715041b490b54075ba54715041b54075bab08454715041b790b490)) = box27679_9_gram77_run32 := by decide +kernel

private def box27679_9_gram77_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram77_run32.bind (run row27679Orientation.signs 32 0x75baa4b8b5a785a7b7a5a475a375b084a054b083a873547153715431b790b490b54075bab5a7b3a7b7a5a375b084b083547153715041b790b490b54075bab5a7b3a7b7a5a375b083b490b54075bab5a7b3a7b7a5a375b084))).map Grid.toRows)
private def box27679_9_gram77_run64 : Option (Grid 12) := box27679_9_gram77_run64Rows.map Grid.ofRows
private theorem box27679_9_gram77_run64_eq : (box27679_9_gram77_run32.bind (run row27679Orientation.signs 32 0x75baa4b8b5a785a7b7a5a475a375b084a054b083a873547153715431b790b490b54075bab5a7b3a7b7a5a375b084b083547153715041b790b490b54075bab5a7b3a7b7a5a375b083b490b54075bab5a7b3a7b7a5a375b084)) = box27679_9_gram77_run64 := by decide +kernel

private def box27679_9_gram77_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram77_run64.bind (run row27679Orientation.signs 12 0x75baa4b8b5a785a7b7a5a475a375b084a054b083a8735471))).map Grid.toRows)
private def box27679_9_gram77_run96 : Option (Grid 12) := box27679_9_gram77_run96Rows.map Grid.ofRows
private theorem box27679_9_gram77_run96_eq : (box27679_9_gram77_run64.bind (run row27679Orientation.signs 12 0x75baa4b8b5a785a7b7a5a475a375b084a054b083a8735471)) = box27679_9_gram77_run96 := by decide +kernel

private theorem box27679_9_gram77_run : box27679_9_gram71_right.bind (run row27679Orientation.signs 108 0x75baa4b8b5a785a7b7a5a475a375b084a054b083a873547153715431b790b490b54075bab5a7b3a7b7a5a375b084b083547153715041b790b490b54075bab5a7b3a7b7a5a375b083b490b54075bab5a7b3a7b7a5a375b084547153715041b490b54075bab5a7a35454715041b54075baa475b08454715041b54075ba54715041b490b54075ba54715041b54075bab08454715041b790b490b54075bab0845073b5435471b790b49075baa397b084b193b083b5435471b790b4909740a387b384b084b0838473807391439043804370437341704154314031) = box27679_9_gram77_run96 :=
  run_from_eq row27679Orientation.signs 32 76 0x75baa4b8b5a785a7b7a5a475a375b084a054b083a873547153715431b790b490b54075bab5a7b3a7b7a5a375b084b083547153715041b790b490b54075bab5a7b3a7b7a5a375b083b490b54075bab5a7b3a7b7a5a375b084547153715041b490b54075bab5a7a35454715041b54075baa475b08454715041b54075ba54715041b490b54075ba54715041b54075bab08454715041b790b490b54075bab0845073b5435471b790b49075baa397b084b193b083b5435471b790b4909740a387b384b084b0838473807391439043804370437341704154314031 box27679_9_gram77_run0_eq (run_from_eq row27679Orientation.signs 32 44 0x75baa4b8b5a785a7b7a5a475a375b084a054b083a873547153715431b790b490b54075bab5a7b3a7b7a5a375b084b083547153715041b790b490b54075bab5a7b3a7b7a5a375b083b490b54075bab5a7b3a7b7a5a375b084547153715041b490b54075bab5a7a35454715041b54075baa475b08454715041b54075ba54715041b490b54075ba54715041b54075bab08454715041b790b490 box27679_9_gram77_run32_eq (run_from_eq row27679Orientation.signs 32 12 0x75baa4b8b5a785a7b7a5a475a375b084a054b083a873547153715431b790b490b54075bab5a7b3a7b7a5a375b084b083547153715041b790b490b54075bab5a7b3a7b7a5a375b083b490b54075bab5a7b3a7b7a5a375b084 box27679_9_gram77_run64_eq (box27679_9_gram77_run96_eq)))

private def box27679_9_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram77_run96 0 0 1 7 (-127525491747535) false).map Grid.toRows)
private def box27679_9_gram77_left : Option (Grid 12) := box27679_9_gram77_leftRows.map Grid.ofRows
private theorem box27679_9_gram77_left_eq : splitChild? row27679Orientation.signs box27679_9_gram77_run96 0 0 1 7 (-127525491747535) false = box27679_9_gram77_left := by decide +kernel

private def box27679_9_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram77_run96 0 0 1 7 (-127525491747535) true).map Grid.toRows)
private def box27679_9_gram77_right : Option (Grid 12) := box27679_9_gram77_rightRows.map Grid.ofRows
private theorem box27679_9_gram77_right_eq : splitChild? row27679Orientation.signs box27679_9_gram77_run96 0 0 1 7 (-127525491747535) true = box27679_9_gram77_right := by decide +kernel

private def box27679_9_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram77_left.bind (run row27679Orientation.signs 13 0x10b9b1a7b097b7a5a175b584b084b05484735471734175317031))).map Grid.toRows)
private def box27679_9_gram78_run0 : Option (Grid 12) := box27679_9_gram78_run0Rows.map Grid.ofRows
private theorem box27679_9_gram78_run0_eq : (box27679_9_gram77_left.bind (run row27679Orientation.signs 13 0x10b9b1a7b097b7a5a175b584b084b05484735471734175317031)) = box27679_9_gram78_run0 := by decide +kernel

private theorem box27679_9_gram78_run : box27679_9_gram77_left.bind (run row27679Orientation.signs 13 0x10b9b1a7b097b7a5a175b584b084b05484735471734175317031) = box27679_9_gram78_run0 :=
  box27679_9_gram78_run0_eq

def box27679_9_gram78 : Tree 12 := .close 13 0x10b9b1a7b097b7a5a175b584b084b05484735471734175317031
private theorem box27679_9_gram78_checked : box27679_9_gram78.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram77_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram78_run (by decide +kernel)

private def box27679_9_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram77_right.bind (run row27679Orientation.signs 32 0xa875a8b485b4b5a48453547153715431a4b0b49075baa0b9a47585b4b5a4b0a4b584b084b754a0545073a971547153715431a9b0a4b0b4909740b54085ba75baa0b9b5a7b7a5a475a175b584b084a854b054a0548073a971a471547153717051543170315031a9b0a4b0b790b490a940974075bab5a785a7b7a5a175b584b084b054a054a8738473a07380735073547153717341704154317031b790b490))).map Grid.toRows)
private def box27679_9_gram79_run0 : Option (Grid 12) := box27679_9_gram79_run0Rows.map Grid.ofRows
private theorem box27679_9_gram79_run0_eq : (box27679_9_gram77_right.bind (run row27679Orientation.signs 32 0xa875a8b485b4b5a48453547153715431a4b0b49075baa0b9a47585b4b5a4b0a4b584b084b754a0545073a971547153715431a9b0a4b0b4909740b54085ba75baa0b9b5a7b7a5a475a175b584b084a854b054a0548073a971a471547153717051543170315031a9b0a4b0b790b490a940974075bab5a785a7b7a5a175b584b084b054a054a8738473a07380735073547153717341704154317031b790b490)) = box27679_9_gram79_run0 := by decide +kernel

private def box27679_9_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram79_run0.bind (run row27679Orientation.signs 32 0xa875a8b485b4b5a48453547153715431a4b0b49075baa0b9a47585b4b5a4b0a4b584b084b754a0545073a971547153715431a9b0a4b0b4909740b54085ba75baa0b9b5a7b7a5a475a175b584b084a854b054a0548073a971a47154715371))).map Grid.toRows)
private def box27679_9_gram79_run32 : Option (Grid 12) := box27679_9_gram79_run32Rows.map Grid.ofRows
private theorem box27679_9_gram79_run32_eq : (box27679_9_gram79_run0.bind (run row27679Orientation.signs 32 0xa875a8b485b4b5a48453547153715431a4b0b49075baa0b9a47585b4b5a4b0a4b584b084b754a0545073a971547153715431a9b0a4b0b4909740b54085ba75baa0b9b5a7b7a5a475a175b584b084a854b054a0548073a971a47154715371)) = box27679_9_gram79_run32 := by decide +kernel

private def box27679_9_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram79_run32.bind (run row27679Orientation.signs 15 0xa875a8b485b4b5a48453547153715431a4b0b49075baa0b9a47585b4b5a4))).map Grid.toRows)
private def box27679_9_gram79_run64 : Option (Grid 12) := box27679_9_gram79_run64Rows.map Grid.ofRows
private theorem box27679_9_gram79_run64_eq : (box27679_9_gram79_run32.bind (run row27679Orientation.signs 15 0xa875a8b485b4b5a48453547153715431a4b0b49075baa0b9a47585b4b5a4)) = box27679_9_gram79_run64 := by decide +kernel

private theorem box27679_9_gram79_run : box27679_9_gram77_right.bind (run row27679Orientation.signs 79 0xa875a8b485b4b5a48453547153715431a4b0b49075baa0b9a47585b4b5a4b0a4b584b084b754a0545073a971547153715431a9b0a4b0b4909740b54085ba75baa0b9b5a7b7a5a475a175b584b084a854b054a0548073a971a471547153717051543170315031a9b0a4b0b790b490a940974075bab5a785a7b7a5a175b584b084b054a054a8738473a07380735073547153717341704154317031b790b490) = box27679_9_gram79_run64 :=
  run_from_eq row27679Orientation.signs 32 47 0xa875a8b485b4b5a48453547153715431a4b0b49075baa0b9a47585b4b5a4b0a4b584b084b754a0545073a971547153715431a9b0a4b0b4909740b54085ba75baa0b9b5a7b7a5a475a175b584b084a854b054a0548073a971a471547153717051543170315031a9b0a4b0b790b490a940974075bab5a785a7b7a5a175b584b084b054a054a8738473a07380735073547153717341704154317031b790b490 box27679_9_gram79_run0_eq (run_from_eq row27679Orientation.signs 32 15 0xa875a8b485b4b5a48453547153715431a4b0b49075baa0b9a47585b4b5a4b0a4b584b084b754a0545073a971547153715431a9b0a4b0b4909740b54085ba75baa0b9b5a7b7a5a475a175b584b084a854b054a0548073a971a47154715371 box27679_9_gram79_run32_eq (box27679_9_gram79_run64_eq))

def box27679_9_gram79 : Tree 12 := .close 79 0xa875a8b485b4b5a48453547153715431a4b0b49075baa0b9a47585b4b5a4b0a4b584b084b754a0545073a971547153715431a9b0a4b0b4909740b54085ba75baa0b9b5a7b7a5a475a175b584b084a854b054a0548073a971a471547153717051543170315031a9b0a4b0b790b490a940974075bab5a785a7b7a5a175b584b084b054a054a8738473a07380735073547153717341704154317031b790b490
private theorem box27679_9_gram79_checked : box27679_9_gram79.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram77_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram79_run (by decide +kernel)

def box27679_9_gram77 : Tree 12 := .split 108 0x75baa4b8b5a785a7b7a5a475a375b084a054b083a873547153715431b790b490b54075bab5a7b3a7b7a5a375b084b083547153715041b790b490b54075bab5a7b3a7b7a5a375b083b490b54075bab5a7b3a7b7a5a375b084547153715041b490b54075bab5a7a35454715041b54075baa475b08454715041b54075ba54715041b490b54075ba54715041b54075bab08454715041b790b490b54075bab0845073b5435471b790b49075baa397b084b193b083b5435471b790b4909740a387b384b084b0838473807391439043804370437341704154314031 1 7 (-127525491747535) box27679_9_gram78 box27679_9_gram79
private theorem box27679_9_gram77_checked : box27679_9_gram77.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram71_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram77_run box27679_9_gram77_left_eq box27679_9_gram77_right_eq box27679_9_gram78_checked box27679_9_gram79_checked

def box27679_9_gram71 : Tree 12 := .split 1 0x7531 3 4 (156774339299916) box27679_9_gram72 box27679_9_gram77
theorem box27679_9_gram71_checked : box27679_9_gram71.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram70_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram71_run box27679_9_gram71_left_eq box27679_9_gram71_right_eq box27679_9_gram72_checked box27679_9_gram77_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
