module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.Bounds

/-! # Gram checks for row 27679 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram72_left.bind (run row27679Orientation.signs 4 0x2173734175313210))).map Grid.toRows)
private def box27679_11_gram73_run0 : Option (Grid 12) := box27679_11_gram73_run0Rows.map Grid.ofRows
private theorem box27679_11_gram73_run0_eq : (box27679_11_gram72_left.bind (run row27679Orientation.signs 4 0x2173734175313210)) = box27679_11_gram73_run0 := by decide +kernel

private theorem box27679_11_gram73_run : box27679_11_gram72_left.bind (run row27679Orientation.signs 4 0x2173734175313210) = box27679_11_gram73_run0 :=
  box27679_11_gram73_run0_eq

private def box27679_11_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram73_run0 0 0 3 4 (156003550849997) false).map Grid.toRows)
private def box27679_11_gram73_left : Option (Grid 12) := box27679_11_gram73_leftRows.map Grid.ofRows
private theorem box27679_11_gram73_left_eq : splitChild? row27679Orientation.signs box27679_11_gram73_run0 0 0 3 4 (156003550849997) false = box27679_11_gram73_left := by decide +kernel

private def box27679_11_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram73_run0 0 0 3 4 (156003550849997) true).map Grid.toRows)
private def box27679_11_gram73_right : Option (Grid 12) := box27679_11_gram73_rightRows.map Grid.ofRows
private theorem box27679_11_gram73_right_eq : splitChild? row27679Orientation.signs box27679_11_gram73_run0 0 0 3 4 (156003550849997) true = box27679_11_gram73_right := by decide +kernel

private def box27679_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram73_left.bind (run row27679Orientation.signs 32 0x75ba5431b54354715341543175bab543547175bab5435471534175bab543547175bab543547175bab5435471a397b790b4909740b084b0838073914390438043704154314031))).map Grid.toRows)
private def box27679_11_gram74_run0 : Option (Grid 12) := box27679_11_gram74_run0Rows.map Grid.ofRows
private theorem box27679_11_gram74_run0_eq : (box27679_11_gram73_left.bind (run row27679Orientation.signs 32 0x75ba5431b54354715341543175bab543547175bab5435471534175bab543547175bab543547175bab5435471a397b790b4909740b084b0838073914390438043704154314031)) = box27679_11_gram74_run0 := by decide +kernel

private def box27679_11_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram74_run0.bind (run row27679Orientation.signs 3 0x75ba5431b543))).map Grid.toRows)
private def box27679_11_gram74_run32 : Option (Grid 12) := box27679_11_gram74_run32Rows.map Grid.ofRows
private theorem box27679_11_gram74_run32_eq : (box27679_11_gram74_run0.bind (run row27679Orientation.signs 3 0x75ba5431b543)) = box27679_11_gram74_run32 := by decide +kernel

private theorem box27679_11_gram74_run : box27679_11_gram73_left.bind (run row27679Orientation.signs 35 0x75ba5431b54354715341543175bab543547175bab5435471534175bab543547175bab543547175bab5435471a397b790b4909740b084b0838073914390438043704154314031) = box27679_11_gram74_run32 :=
  run_from_eq row27679Orientation.signs 32 3 0x75ba5431b54354715341543175bab543547175bab5435471534175bab543547175bab543547175bab5435471a397b790b4909740b084b0838073914390438043704154314031 box27679_11_gram74_run0_eq (box27679_11_gram74_run32_eq)

private def box27679_11_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram74_run32 0 0 1 7 (-125374102099792) false).map Grid.toRows)
private def box27679_11_gram74_left : Option (Grid 12) := box27679_11_gram74_leftRows.map Grid.ofRows
private theorem box27679_11_gram74_left_eq : splitChild? row27679Orientation.signs box27679_11_gram74_run32 0 0 1 7 (-125374102099792) false = box27679_11_gram74_left := by decide +kernel

private def box27679_11_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram74_run32 0 0 1 7 (-125374102099792) true).map Grid.toRows)
private def box27679_11_gram74_right : Option (Grid 12) := box27679_11_gram74_rightRows.map Grid.ofRows
private theorem box27679_11_gram74_right_eq : splitChild? row27679Orientation.signs box27679_11_gram74_run32 0 0 1 7 (-125374102099792) true = box27679_11_gram74_right := by decide +kernel

private def box27679_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram74_left.bind (run row27679Orientation.signs 32 0xa185a175a8b485b4b5a4a174a471547175415431a4b0b490a190854075baa0b9b0a7a175a054b793b0835073b543a97154715371705175415431a9b0a4b0a47075bab5a7b3a7a375a175a054a973a073b543a172a4715471a05153415041a321b790b49097402130321075baa387a175b793b08321738073b543a17254713271754173417041))).map Grid.toRows)
private def box27679_11_gram75_run0 : Option (Grid 12) := box27679_11_gram75_run0Rows.map Grid.ofRows
private theorem box27679_11_gram75_run0_eq : (box27679_11_gram74_left.bind (run row27679Orientation.signs 32 0xa185a175a8b485b4b5a4a174a471547175415431a4b0b490a190854075baa0b9b0a7a175a054b793b0835073b543a97154715371705175415431a9b0a4b0a47075bab5a7b3a7a375a175a054a973a073b543a172a4715471a05153415041a321b790b49097402130321075baa387a175b793b08321738073b543a17254713271754173417041)) = box27679_11_gram75_run0 := by decide +kernel

private def box27679_11_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram75_run0.bind (run row27679Orientation.signs 32 0xa185a175a8b485b4b5a4a174a471547175415431a4b0b490a190854075baa0b9b0a7a175a054b793b0835073b543a97154715371705175415431a9b0a4b0a47075bab5a7b3a7))).map Grid.toRows)
private def box27679_11_gram75_run32 : Option (Grid 12) := box27679_11_gram75_run32Rows.map Grid.ofRows
private theorem box27679_11_gram75_run32_eq : (box27679_11_gram75_run0.bind (run row27679Orientation.signs 32 0xa185a175a8b485b4b5a4a174a471547175415431a4b0b490a190854075baa0b9b0a7a175a054b793b0835073b543a97154715371705175415431a9b0a4b0a47075bab5a7b3a7)) = box27679_11_gram75_run32 := by decide +kernel

private def box27679_11_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram75_run32.bind (run row27679Orientation.signs 3 0xa185a175a8b4))).map Grid.toRows)
private def box27679_11_gram75_run64 : Option (Grid 12) := box27679_11_gram75_run64Rows.map Grid.ofRows
private theorem box27679_11_gram75_run64_eq : (box27679_11_gram75_run32.bind (run row27679Orientation.signs 3 0xa185a175a8b4)) = box27679_11_gram75_run64 := by decide +kernel

private theorem box27679_11_gram75_run : box27679_11_gram74_left.bind (run row27679Orientation.signs 67 0xa185a175a8b485b4b5a4a174a471547175415431a4b0b490a190854075baa0b9b0a7a175a054b793b0835073b543a97154715371705175415431a9b0a4b0a47075bab5a7b3a7a375a175a054a973a073b543a172a4715471a05153415041a321b790b49097402130321075baa387a175b793b08321738073b543a17254713271754173417041) = box27679_11_gram75_run64 :=
  run_from_eq row27679Orientation.signs 32 35 0xa185a175a8b485b4b5a4a174a471547175415431a4b0b490a190854075baa0b9b0a7a175a054b793b0835073b543a97154715371705175415431a9b0a4b0a47075bab5a7b3a7a375a175a054a973a073b543a172a4715471a05153415041a321b790b49097402130321075baa387a175b793b08321738073b543a17254713271754173417041 box27679_11_gram75_run0_eq (run_from_eq row27679Orientation.signs 32 3 0xa185a175a8b485b4b5a4a174a471547175415431a4b0b490a190854075baa0b9b0a7a175a054b793b0835073b543a97154715371705175415431a9b0a4b0a47075bab5a7b3a7 box27679_11_gram75_run32_eq (box27679_11_gram75_run64_eq))

def box27679_11_gram75 : Tree 12 := .close 67 0xa185a175a8b485b4b5a4a174a471547175415431a4b0b490a190854075baa0b9b0a7a175a054b793b0835073b543a97154715371705175415431a9b0a4b0a47075bab5a7b3a7a375a175a054a973a073b543a172a4715471a05153415041a321b790b49097402130321075baa387a175b793b08321738073b543a17254713271754173417041
private theorem box27679_11_gram75_checked : box27679_11_gram75.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram74_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram75_run (by decide +kernel)

private def box27679_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram74_right.bind (run row27679Orientation.signs 32 0x85a7a854a47185a7a175a854a471547175ba85a7a175b5435471754153415431a821321075baa175b5435471754153412130321075ba5471b790b4909740213075baa387b0838073b5435471327173417041))).map Grid.toRows)
private def box27679_11_gram76_run0 : Option (Grid 12) := box27679_11_gram76_run0Rows.map Grid.ofRows
private theorem box27679_11_gram76_run0_eq : (box27679_11_gram74_right.bind (run row27679Orientation.signs 32 0x85a7a854a47185a7a175a854a471547175ba85a7a175b5435471754153415431a821321075baa175b5435471754153412130321075ba5471b790b4909740213075baa387b0838073b5435471327173417041)) = box27679_11_gram76_run0 := by decide +kernel

private def box27679_11_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram76_run0.bind (run row27679Orientation.signs 9 0x85a7a854a47185a7a175a854a471547175ba))).map Grid.toRows)
private def box27679_11_gram76_run32 : Option (Grid 12) := box27679_11_gram76_run32Rows.map Grid.ofRows
private theorem box27679_11_gram76_run32_eq : (box27679_11_gram76_run0.bind (run row27679Orientation.signs 9 0x85a7a854a47185a7a175a854a471547175ba)) = box27679_11_gram76_run32 := by decide +kernel

private theorem box27679_11_gram76_run : box27679_11_gram74_right.bind (run row27679Orientation.signs 41 0x85a7a854a47185a7a175a854a471547175ba85a7a175b5435471754153415431a821321075baa175b5435471754153412130321075ba5471b790b4909740213075baa387b0838073b5435471327173417041) = box27679_11_gram76_run32 :=
  run_from_eq row27679Orientation.signs 32 9 0x85a7a854a47185a7a175a854a471547175ba85a7a175b5435471754153415431a821321075baa175b5435471754153412130321075ba5471b790b4909740213075baa387b0838073b5435471327173417041 box27679_11_gram76_run0_eq (box27679_11_gram76_run32_eq)

private def box27679_11_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram76_run32 0 0 3 4 (151142998268778) false).map Grid.toRows)
private def box27679_11_gram76_left : Option (Grid 12) := box27679_11_gram76_leftRows.map Grid.ofRows
private theorem box27679_11_gram76_left_eq : splitChild? row27679Orientation.signs box27679_11_gram76_run32 0 0 3 4 (151142998268778) false = box27679_11_gram76_left := by decide +kernel

private def box27679_11_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram76_run32 0 0 3 4 (151142998268778) true).map Grid.toRows)
private def box27679_11_gram76_right : Option (Grid 12) := box27679_11_gram76_rightRows.map Grid.ofRows
private theorem box27679_11_gram76_right_eq : splitChild? row27679Orientation.signs box27679_11_gram76_run32 0 0 3 4 (151142998268778) true = box27679_11_gram76_right := by decide +kernel

private def box27679_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram76_left.bind (run row27679Orientation.signs 32 0x40a5a475a0b450b4b5a4b0a4b084a4715471a4b0b49075baa0b9b5a7b0a7b7a5a175b084a05475a3a973a173a073a453b543a132a971a4715471b790b49097408430213075baa387a375a175b084a854a354a054b083a4738073b54391439043804332717541734153417041504154314031))).map Grid.toRows)
private def box27679_11_gram77_run0 : Option (Grid 12) := box27679_11_gram77_run0Rows.map Grid.ofRows
private theorem box27679_11_gram77_run0_eq : (box27679_11_gram76_left.bind (run row27679Orientation.signs 32 0x40a5a475a0b450b4b5a4b0a4b084a4715471a4b0b49075baa0b9b5a7b0a7b7a5a175b084a05475a3a973a173a073a453b543a132a971a4715471b790b49097408430213075baa387a375a175b084a854a354a054b083a4738073b54391439043804332717541734153417041504154314031)) = box27679_11_gram77_run0 := by decide +kernel

private def box27679_11_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram77_run0.bind (run row27679Orientation.signs 25 0x40a5a475a0b450b4b5a4b0a4b084a4715471a4b0b49075baa0b9b5a7b0a7b7a5a175b084a05475a3a973a173a073a453b543))).map Grid.toRows)
private def box27679_11_gram77_run32 : Option (Grid 12) := box27679_11_gram77_run32Rows.map Grid.ofRows
private theorem box27679_11_gram77_run32_eq : (box27679_11_gram77_run0.bind (run row27679Orientation.signs 25 0x40a5a475a0b450b4b5a4b0a4b084a4715471a4b0b49075baa0b9b5a7b0a7b7a5a175b084a05475a3a973a173a073a453b543)) = box27679_11_gram77_run32 := by decide +kernel

private theorem box27679_11_gram77_run : box27679_11_gram76_left.bind (run row27679Orientation.signs 57 0x40a5a475a0b450b4b5a4b0a4b084a4715471a4b0b49075baa0b9b5a7b0a7b7a5a175b084a05475a3a973a173a073a453b543a132a971a4715471b790b49097408430213075baa387a375a175b084a854a354a054b083a4738073b54391439043804332717541734153417041504154314031) = box27679_11_gram77_run32 :=
  run_from_eq row27679Orientation.signs 32 25 0x40a5a475a0b450b4b5a4b0a4b084a4715471a4b0b49075baa0b9b5a7b0a7b7a5a175b084a05475a3a973a173a073a453b543a132a971a4715471b790b49097408430213075baa387a375a175b084a854a354a054b083a4738073b54391439043804332717541734153417041504154314031 box27679_11_gram77_run0_eq (box27679_11_gram77_run32_eq)

def box27679_11_gram77 : Tree 12 := .close 57 0x40a5a475a0b450b4b5a4b0a4b084a4715471a4b0b49075baa0b9b5a7b0a7b7a5a175b084a05475a3a973a173a073a453b543a132a971a4715471b790b49097408430213075baa387a375a175b084a854a354a054b083a4738073b54391439043804332717541734153417041504154314031
private theorem box27679_11_gram77_checked : box27679_11_gram77.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram76_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram77_run (by decide +kernel)

private def box27679_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram76_right.bind (run row27679Orientation.signs 32 0xb097b7a5b5a4b0a4a054a4b0b490b54075baa0b9a475b0a4b054a054b083a073a971a4715471a051754150415431b790b490b54075bab5a7b3a7a475a375a175b084a354b054b54350435471537175bab5a7b5435471b790b490974075baa387b384b084b793b08384738073b543914390438043734170414031))).map Grid.toRows)
private def box27679_11_gram78_run0 : Option (Grid 12) := box27679_11_gram78_run0Rows.map Grid.ofRows
private theorem box27679_11_gram78_run0_eq : (box27679_11_gram76_right.bind (run row27679Orientation.signs 32 0xb097b7a5b5a4b0a4a054a4b0b490b54075baa0b9a475b0a4b054a054b083a073a971a4715471a051754150415431b790b490b54075bab5a7b3a7a475a375a175b084a354b054b54350435471537175bab5a7b5435471b790b490974075baa387b384b084b793b08384738073b543914390438043734170414031)) = box27679_11_gram78_run0 := by decide +kernel

private def box27679_11_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram78_run0.bind (run row27679Orientation.signs 29 0xb097b7a5b5a4b0a4a054a4b0b490b54075baa0b9a475b0a4b054a054b083a073a971a4715471a051754150415431b790b490b54075bab5a7b3a7))).map Grid.toRows)
private def box27679_11_gram78_run32 : Option (Grid 12) := box27679_11_gram78_run32Rows.map Grid.ofRows
private theorem box27679_11_gram78_run32_eq : (box27679_11_gram78_run0.bind (run row27679Orientation.signs 29 0xb097b7a5b5a4b0a4a054a4b0b490b54075baa0b9a475b0a4b054a054b083a073a971a4715471a051754150415431b790b490b54075bab5a7b3a7)) = box27679_11_gram78_run32 := by decide +kernel

private theorem box27679_11_gram78_run : box27679_11_gram76_right.bind (run row27679Orientation.signs 61 0xb097b7a5b5a4b0a4a054a4b0b490b54075baa0b9a475b0a4b054a054b083a073a971a4715471a051754150415431b790b490b54075bab5a7b3a7a475a375a175b084a354b054b54350435471537175bab5a7b5435471b790b490974075baa387b384b084b793b08384738073b543914390438043734170414031) = box27679_11_gram78_run32 :=
  run_from_eq row27679Orientation.signs 32 29 0xb097b7a5b5a4b0a4a054a4b0b490b54075baa0b9a475b0a4b054a054b083a073a971a4715471a051754150415431b790b490b54075bab5a7b3a7a475a375a175b084a354b054b54350435471537175bab5a7b5435471b790b490974075baa387b384b084b793b08384738073b543914390438043734170414031 box27679_11_gram78_run0_eq (box27679_11_gram78_run32_eq)

def box27679_11_gram78 : Tree 12 := .close 61 0xb097b7a5b5a4b0a4a054a4b0b490b54075baa0b9a475b0a4b054a054b083a073a971a4715471a051754150415431b790b490b54075bab5a7b3a7a475a375a175b084a354b054b54350435471537175bab5a7b5435471b790b490974075baa387b384b084b793b08384738073b543914390438043734170414031
private theorem box27679_11_gram78_checked : box27679_11_gram78.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram76_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram78_run (by decide +kernel)

def box27679_11_gram76 : Tree 12 := .split 41 0x85a7a854a47185a7a175a854a471547175ba85a7a175b5435471754153415431a821321075baa175b5435471754153412130321075ba5471b790b4909740213075baa387b0838073b5435471327173417041 3 4 (151142998268778) box27679_11_gram77 box27679_11_gram78
private theorem box27679_11_gram76_checked : box27679_11_gram76.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram74_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram76_run box27679_11_gram76_left_eq box27679_11_gram76_right_eq box27679_11_gram77_checked box27679_11_gram78_checked

def box27679_11_gram74 : Tree 12 := .split 35 0x75ba5431b54354715341543175bab543547175bab5435471534175bab543547175bab543547175bab5435471a397b790b4909740b084b0838073914390438043704154314031 1 7 (-125374102099792) box27679_11_gram75 box27679_11_gram76
private theorem box27679_11_gram74_checked : box27679_11_gram74.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram73_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram74_run box27679_11_gram74_left_eq box27679_11_gram74_right_eq box27679_11_gram75_checked box27679_11_gram76_checked

private def box27679_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram73_right.bind (run row27679Orientation.signs 32 0x75bab540b084547153415041b790b49075bab540b08454715041b49075bab084b790b490b540b084547175ba5041b790b490b5405471504175bab084b5435471b790b49075bab084b5435471b790b490b0839740b384819384738073984391439043804370437341704154314031))).map Grid.toRows)
private def box27679_11_gram79_run0 : Option (Grid 12) := box27679_11_gram79_run0Rows.map Grid.ofRows
private theorem box27679_11_gram79_run0_eq : (box27679_11_gram73_right.bind (run row27679Orientation.signs 32 0x75bab540b084547153415041b790b49075bab540b08454715041b49075bab084b790b490b540b084547175ba5041b790b490b5405471504175bab084b5435471b790b49075bab084b5435471b790b490b0839740b384819384738073984391439043804370437341704154314031)) = box27679_11_gram79_run0 := by decide +kernel

private def box27679_11_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram79_run0.bind (run row27679Orientation.signs 23 0x75bab540b084547153415041b790b49075bab540b08454715041b49075bab084b790b490b540b084547175ba5041))).map Grid.toRows)
private def box27679_11_gram79_run32 : Option (Grid 12) := box27679_11_gram79_run32Rows.map Grid.ofRows
private theorem box27679_11_gram79_run32_eq : (box27679_11_gram79_run0.bind (run row27679Orientation.signs 23 0x75bab540b084547153415041b790b49075bab540b08454715041b49075bab084b790b490b540b084547175ba5041)) = box27679_11_gram79_run32 := by decide +kernel

private theorem box27679_11_gram79_run : box27679_11_gram73_right.bind (run row27679Orientation.signs 55 0x75bab540b084547153415041b790b49075bab540b08454715041b49075bab084b790b490b540b084547175ba5041b790b490b5405471504175bab084b5435471b790b49075bab084b5435471b790b490b0839740b384819384738073984391439043804370437341704154314031) = box27679_11_gram79_run32 :=
  run_from_eq row27679Orientation.signs 32 23 0x75bab540b084547153415041b790b49075bab540b08454715041b49075bab084b790b490b540b084547175ba5041b790b490b5405471504175bab084b5435471b790b49075bab084b5435471b790b490b0839740b384819384738073984391439043804370437341704154314031 box27679_11_gram79_run0_eq (box27679_11_gram79_run32_eq)

private def box27679_11_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram79_run32 0 0 1 7 (-125374102099792) false).map Grid.toRows)
private def box27679_11_gram79_left : Option (Grid 12) := box27679_11_gram79_leftRows.map Grid.ofRows
private theorem box27679_11_gram79_left_eq : splitChild? row27679Orientation.signs box27679_11_gram79_run32 0 0 1 7 (-125374102099792) false = box27679_11_gram79_left := by decide +kernel

private def box27679_11_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram79_run32 0 0 1 7 (-125374102099792) true).map Grid.toRows)
private def box27679_11_gram79_right : Option (Grid 12) := box27679_11_gram79_rightRows.map Grid.ofRows
private theorem box27679_11_gram79_right_eq : splitChild? row27679Orientation.signs box27679_11_gram79_run32 0 0 1 7 (-125374102099792) true = box27679_11_gram79_right := by decide +kernel

private def box27679_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram79_left.bind (run row27679Orientation.signs 32 0x10a5a185a175a8b485b4a0b450b4b5a4b084b054a054a473a4715471a0515431b490854075bab5a7a387b7a5a175b584b084847380735073a0728571547153717341753154317031b790))).map Grid.toRows)
private def box27679_11_gram80_run0 : Option (Grid 12) := box27679_11_gram80_run0Rows.map Grid.ofRows
private theorem box27679_11_gram80_run0_eq : (box27679_11_gram79_left.bind (run row27679Orientation.signs 32 0x10a5a185a175a8b485b4a0b450b4b5a4b084b054a054a473a4715471a0515431b490854075bab5a7a387b7a5a175b584b084847380735073a0728571547153717341753154317031b790)) = box27679_11_gram80_run0 := by decide +kernel

private def box27679_11_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram80_run0.bind (run row27679Orientation.signs 5 0x10a5a185a175a8b485b4))).map Grid.toRows)
private def box27679_11_gram80_run32 : Option (Grid 12) := box27679_11_gram80_run32Rows.map Grid.ofRows
private theorem box27679_11_gram80_run32_eq : (box27679_11_gram80_run0.bind (run row27679Orientation.signs 5 0x10a5a185a175a8b485b4)) = box27679_11_gram80_run32 := by decide +kernel

private theorem box27679_11_gram80_run : box27679_11_gram79_left.bind (run row27679Orientation.signs 37 0x10a5a185a175a8b485b4a0b450b4b5a4b084b054a054a473a4715471a0515431b490854075bab5a7a387b7a5a175b584b084847380735073a0728571547153717341753154317031b790) = box27679_11_gram80_run32 :=
  run_from_eq row27679Orientation.signs 32 5 0x10a5a185a175a8b485b4a0b450b4b5a4b084b054a054a473a4715471a0515431b490854075bab5a7a387b7a5a175b584b084847380735073a0728571547153717341753154317031b790 box27679_11_gram80_run0_eq (box27679_11_gram80_run32_eq)

def box27679_11_gram80 : Tree 12 := .close 37 0x10a5a185a175a8b485b4a0b450b4b5a4b084b054a054a473a4715471a0515431b490854075bab5a7a387b7a5a175b584b084847380735073a0728571547153717341753154317031b790
private theorem box27679_11_gram80_checked : box27679_11_gram80.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram79_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram80_run (by decide +kernel)

private def box27679_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram79_right.bind (run row27679Orientation.signs 32 0x75a3735175ba53a7a387a375a8b4b790b490b54075baa397a475b084b054a971547153715431b790b490b54075bab5a7b7a5b084b054b790b4909740b54075bab5a7b7a5a175b084b05454715371705154315031b790b490b54075bab5a7b7a5b054547153715431b54075bab5a7b7a554715031b54075bab5a7b084507354715371b790b490b7409740b54075bab084807350417031b790b4909740b540b0848473807354717341704150417031))).map Grid.toRows)
private def box27679_11_gram81_run0 : Option (Grid 12) := box27679_11_gram81_run0Rows.map Grid.ofRows
private theorem box27679_11_gram81_run0_eq : (box27679_11_gram79_right.bind (run row27679Orientation.signs 32 0x75a3735175ba53a7a387a375a8b4b790b490b54075baa397a475b084b054a971547153715431b790b490b54075bab5a7b7a5b084b054b790b4909740b54075bab5a7b7a5a175b084b05454715371705154315031b790b490b54075bab5a7b7a5b054547153715431b54075bab5a7b7a554715031b54075bab5a7b084507354715371b790b490b7409740b54075bab084807350417031b790b4909740b540b0848473807354717341704150417031)) = box27679_11_gram81_run0 := by decide +kernel

private def box27679_11_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram81_run0.bind (run row27679Orientation.signs 32 0x75a3735175ba53a7a387a375a8b4b790b490b54075baa397a475b084b054a971547153715431b790b490b54075bab5a7b7a5b084b054b790b4909740b54075bab5a7b7a5a175b084b05454715371705154315031b790b490b54075bab5a7b7a5b054547153715431b54075bab5a7))).map Grid.toRows)
private def box27679_11_gram81_run32 : Option (Grid 12) := box27679_11_gram81_run32Rows.map Grid.ofRows
private theorem box27679_11_gram81_run32_eq : (box27679_11_gram81_run0.bind (run row27679Orientation.signs 32 0x75a3735175ba53a7a387a375a8b4b790b490b54075baa397a475b084b054a971547153715431b790b490b54075bab5a7b7a5b084b054b790b4909740b54075bab5a7b7a5a175b084b05454715371705154315031b790b490b54075bab5a7b7a5b054547153715431b54075bab5a7)) = box27679_11_gram81_run32 := by decide +kernel

private def box27679_11_gram81_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram81_run32.bind (run row27679Orientation.signs 23 0x75a3735175ba53a7a387a375a8b4b790b490b54075baa397a475b084b054a971547153715431b790b490b54075ba))).map Grid.toRows)
private def box27679_11_gram81_run64 : Option (Grid 12) := box27679_11_gram81_run64Rows.map Grid.ofRows
private theorem box27679_11_gram81_run64_eq : (box27679_11_gram81_run32.bind (run row27679Orientation.signs 23 0x75a3735175ba53a7a387a375a8b4b790b490b54075baa397a475b084b054a971547153715431b790b490b54075ba)) = box27679_11_gram81_run64 := by decide +kernel

private theorem box27679_11_gram81_run : box27679_11_gram79_right.bind (run row27679Orientation.signs 87 0x75a3735175ba53a7a387a375a8b4b790b490b54075baa397a475b084b054a971547153715431b790b490b54075bab5a7b7a5b084b054b790b4909740b54075bab5a7b7a5a175b084b05454715371705154315031b790b490b54075bab5a7b7a5b054547153715431b54075bab5a7b7a554715031b54075bab5a7b084507354715371b790b490b7409740b54075bab084807350417031b790b4909740b540b0848473807354717341704150417031) = box27679_11_gram81_run64 :=
  run_from_eq row27679Orientation.signs 32 55 0x75a3735175ba53a7a387a375a8b4b790b490b54075baa397a475b084b054a971547153715431b790b490b54075bab5a7b7a5b084b054b790b4909740b54075bab5a7b7a5a175b084b05454715371705154315031b790b490b54075bab5a7b7a5b054547153715431b54075bab5a7b7a554715031b54075bab5a7b084507354715371b790b490b7409740b54075bab084807350417031b790b4909740b540b0848473807354717341704150417031 box27679_11_gram81_run0_eq (run_from_eq row27679Orientation.signs 32 23 0x75a3735175ba53a7a387a375a8b4b790b490b54075baa397a475b084b054a971547153715431b790b490b54075bab5a7b7a5b084b054b790b4909740b54075bab5a7b7a5a175b084b05454715371705154315031b790b490b54075bab5a7b7a5b054547153715431b54075bab5a7 box27679_11_gram81_run32_eq (box27679_11_gram81_run64_eq))

def box27679_11_gram81 : Tree 12 := .close 87 0x75a3735175ba53a7a387a375a8b4b790b490b54075baa397a475b084b054a971547153715431b790b490b54075bab5a7b7a5b084b054b790b4909740b54075bab5a7b7a5a175b084b05454715371705154315031b790b490b54075bab5a7b7a5b054547153715431b54075bab5a7b7a554715031b54075bab5a7b084507354715371b790b490b7409740b54075bab084807350417031b790b4909740b540b0848473807354717341704150417031
private theorem box27679_11_gram81_checked : box27679_11_gram81.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram79_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram81_run (by decide +kernel)

def box27679_11_gram79 : Tree 12 := .split 55 0x75bab540b084547153415041b790b49075bab540b08454715041b49075bab084b790b490b540b084547175ba5041b790b490b5405471504175bab084b5435471b790b49075bab084b5435471b790b490b0839740b384819384738073984391439043804370437341704154314031 1 7 (-125374102099792) box27679_11_gram80 box27679_11_gram81
private theorem box27679_11_gram79_checked : box27679_11_gram79.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram73_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram79_run box27679_11_gram79_left_eq box27679_11_gram79_right_eq box27679_11_gram80_checked box27679_11_gram81_checked

def box27679_11_gram73 : Tree 12 := .split 4 0x2173734175313210 3 4 (156003550849997) box27679_11_gram74 box27679_11_gram79
theorem box27679_11_gram73_checked : box27679_11_gram73.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram72_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram73_run box27679_11_gram73_left_eq box27679_11_gram73_right_eq box27679_11_gram74_checked box27679_11_gram79_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
