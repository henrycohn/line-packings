module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.Bounds

/-! # Gram checks for row 27679 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram56_left.bind (run row27679Orientation.signs 2 0x75415431))).map Grid.toRows)
private def box27679_12_gram57_run0 : Option (Grid 12) := box27679_12_gram57_run0Rows.map Grid.ofRows
private theorem box27679_12_gram57_run0_eq : (box27679_12_gram56_left.bind (run row27679Orientation.signs 2 0x75415431)) = box27679_12_gram57_run0 := by decide +kernel

private theorem box27679_12_gram57_run : box27679_12_gram56_left.bind (run row27679Orientation.signs 2 0x75415431) = box27679_12_gram57_run0 :=
  box27679_12_gram57_run0_eq

private def box27679_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram57_run0 0 0 1 7 (-115355048492978) false).map Grid.toRows)
private def box27679_12_gram57_left : Option (Grid 12) := box27679_12_gram57_leftRows.map Grid.ofRows
private theorem box27679_12_gram57_left_eq : splitChild? row27679Orientation.signs box27679_12_gram57_run0 0 0 1 7 (-115355048492978) false = box27679_12_gram57_left := by decide +kernel

private def box27679_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram57_run0 0 0 1 7 (-115355048492978) true).map Grid.toRows)
private def box27679_12_gram57_right : Option (Grid 12) := box27679_12_gram57_rightRows.map Grid.ofRows
private theorem box27679_12_gram57_right_eq : splitChild? row27679Orientation.signs box27679_12_gram57_run0 0 0 1 7 (-115355048492978) true = box27679_12_gram57_right := by decide +kernel

private def box27679_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram57_left.bind (run row27679Orientation.signs 8 0xa1723210213054718271327197417541))).map Grid.toRows)
private def box27679_12_gram58_run0 : Option (Grid 12) := box27679_12_gram58_run0Rows.map Grid.ofRows
private theorem box27679_12_gram58_run0_eq : (box27679_12_gram57_left.bind (run row27679Orientation.signs 8 0xa1723210213054718271327197417541)) = box27679_12_gram58_run0 := by decide +kernel

private theorem box27679_12_gram58_run : box27679_12_gram57_left.bind (run row27679Orientation.signs 8 0xa1723210213054718271327197417541) = box27679_12_gram58_run0 :=
  box27679_12_gram58_run0_eq

private def box27679_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram58_run0 0 0 3 4 (136376148638896) false).map Grid.toRows)
private def box27679_12_gram58_left : Option (Grid 12) := box27679_12_gram58_leftRows.map Grid.ofRows
private theorem box27679_12_gram58_left_eq : splitChild? row27679Orientation.signs box27679_12_gram58_run0 0 0 3 4 (136376148638896) false = box27679_12_gram58_left := by decide +kernel

private def box27679_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram58_run0 0 0 3 4 (136376148638896) true).map Grid.toRows)
private def box27679_12_gram58_right : Option (Grid 12) := box27679_12_gram58_rightRows.map Grid.ofRows
private theorem box27679_12_gram58_right_eq : splitChild? row27679Orientation.signs box27679_12_gram58_run0 0 0 3 4 (136376148638896) true = box27679_12_gram58_right := by decide +kernel

private def box27679_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram58_left.bind (run row27679Orientation.signs 32 0xa175a174715475a354a3a453a3b953a7a38773a5a475a375735475a354715341a9b0a940a387a475a375b084a854a054805475a3a073a453a4715471a05185a753a7a387a375a175a17475a3a4535341a82121303210a387a354a172a4715471a8212130a397a1757563b043904332717541734153417041504154314031))).map Grid.toRows)
private def box27679_12_gram59_run0 : Option (Grid 12) := box27679_12_gram59_run0Rows.map Grid.ofRows
private theorem box27679_12_gram59_run0_eq : (box27679_12_gram58_left.bind (run row27679Orientation.signs 32 0xa175a174715475a354a3a453a3b953a7a38773a5a475a375735475a354715341a9b0a940a387a475a375b084a854a054805475a3a073a453a4715471a05185a753a7a387a375a175a17475a3a4535341a82121303210a387a354a172a4715471a8212130a397a1757563b043904332717541734153417041504154314031)) = box27679_12_gram59_run0 := by decide +kernel

private def box27679_12_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram59_run0.bind (run row27679Orientation.signs 31 0xa175a174715475a354a3a453a3b953a7a38773a5a475a375735475a354715341a9b0a940a387a475a375b084a854a054805475a3a073a453a4715471a051))).map Grid.toRows)
private def box27679_12_gram59_run32 : Option (Grid 12) := box27679_12_gram59_run32Rows.map Grid.ofRows
private theorem box27679_12_gram59_run32_eq : (box27679_12_gram59_run0.bind (run row27679Orientation.signs 31 0xa175a174715475a354a3a453a3b953a7a38773a5a475a375735475a354715341a9b0a940a387a475a375b084a854a054805475a3a073a453a4715471a051)) = box27679_12_gram59_run32 := by decide +kernel

private theorem box27679_12_gram59_run : box27679_12_gram58_left.bind (run row27679Orientation.signs 63 0xa175a174715475a354a3a453a3b953a7a38773a5a475a375735475a354715341a9b0a940a387a475a375b084a854a054805475a3a073a453a4715471a05185a753a7a387a375a175a17475a3a4535341a82121303210a387a354a172a4715471a8212130a397a1757563b043904332717541734153417041504154314031) = box27679_12_gram59_run32 :=
  run_from_eq row27679Orientation.signs 32 31 0xa175a174715475a354a3a453a3b953a7a38773a5a475a375735475a354715341a9b0a940a387a475a375b084a854a054805475a3a073a453a4715471a05185a753a7a387a375a175a17475a3a4535341a82121303210a387a354a172a4715471a8212130a397a1757563b043904332717541734153417041504154314031 box27679_12_gram59_run0_eq (box27679_12_gram59_run32_eq)

def box27679_12_gram59 : Tree 12 := .close 63 0xa175a174715475a354a3a453a3b953a7a38773a5a475a375735475a354715341a9b0a940a387a475a375b084a854a054805475a3a073a453a4715471a05185a753a7a387a375a175a17475a3a4535341a82121303210a387a354a172a4715471a8212130a397a1757563b043904332717541734153417041504154314031
private theorem box27679_12_gram59_checked : box27679_12_gram59.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram58_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram59_run (by decide +kernel)

private def box27679_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram58_right.bind (run row27679Orientation.signs 7 0xb384b084b1939143904380434031))).map Grid.toRows)
private def box27679_12_gram60_run0 : Option (Grid 12) := box27679_12_gram60_run0Rows.map Grid.ofRows
private theorem box27679_12_gram60_run0_eq : (box27679_12_gram58_right.bind (run row27679Orientation.signs 7 0xb384b084b1939143904380434031)) = box27679_12_gram60_run0 := by decide +kernel

private theorem box27679_12_gram60_run : box27679_12_gram58_right.bind (run row27679Orientation.signs 7 0xb384b084b1939143904380434031) = box27679_12_gram60_run0 :=
  box27679_12_gram60_run0_eq

private def box27679_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram60_run0 0 0 1 7 (-124231737193830) false).map Grid.toRows)
private def box27679_12_gram60_left : Option (Grid 12) := box27679_12_gram60_leftRows.map Grid.ofRows
private theorem box27679_12_gram60_left_eq : splitChild? row27679Orientation.signs box27679_12_gram60_run0 0 0 1 7 (-124231737193830) false = box27679_12_gram60_left := by decide +kernel

private def box27679_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram60_run0 0 0 1 7 (-124231737193830) true).map Grid.toRows)
private def box27679_12_gram60_right : Option (Grid 12) := box27679_12_gram60_rightRows.map Grid.ofRows
private theorem box27679_12_gram60_right_eq : splitChild? row27679Orientation.signs box27679_12_gram60_run0 0 0 1 7 (-124231737193830) true = box27679_12_gram60_right := by decide +kernel

private def box27679_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram60_left.bind (run row27679Orientation.signs 32 0x90baa0b9b0a7a054b793b083a073a453a971a47154715341b3a7a387b7a5a375a175a05475a3547153415041a821a387a375a17575a3b793a973a821a32197402130a397a387a17580737563b54382713271754173417041))).map Grid.toRows)
private def box27679_12_gram61_run0 : Option (Grid 12) := box27679_12_gram61_run0Rows.map Grid.ofRows
private theorem box27679_12_gram61_run0_eq : (box27679_12_gram60_left.bind (run row27679Orientation.signs 32 0x90baa0b9b0a7a054b793b083a073a453a971a47154715341b3a7a387b7a5a375a175a05475a3547153415041a821a387a375a17575a3b793a973a821a32197402130a397a387a17580737563b54382713271754173417041)) = box27679_12_gram61_run0 := by decide +kernel

private def box27679_12_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram61_run0.bind (run row27679Orientation.signs 12 0x90baa0b9b0a7a054b793b083a073a453a971a47154715341))).map Grid.toRows)
private def box27679_12_gram61_run32 : Option (Grid 12) := box27679_12_gram61_run32Rows.map Grid.ofRows
private theorem box27679_12_gram61_run32_eq : (box27679_12_gram61_run0.bind (run row27679Orientation.signs 12 0x90baa0b9b0a7a054b793b083a073a453a971a47154715341)) = box27679_12_gram61_run32 := by decide +kernel

private theorem box27679_12_gram61_run : box27679_12_gram60_left.bind (run row27679Orientation.signs 44 0x90baa0b9b0a7a054b793b083a073a453a971a47154715341b3a7a387b7a5a375a175a05475a3547153415041a821a387a375a17575a3b793a973a821a32197402130a397a387a17580737563b54382713271754173417041) = box27679_12_gram61_run32 :=
  run_from_eq row27679Orientation.signs 32 12 0x90baa0b9b0a7a054b793b083a073a453a971a47154715341b3a7a387b7a5a375a175a05475a3547153415041a821a387a375a17575a3b793a973a821a32197402130a397a387a17580737563b54382713271754173417041 box27679_12_gram61_run0_eq (box27679_12_gram61_run32_eq)

def box27679_12_gram61 : Tree 12 := .close 44 0x90baa0b9b0a7a054b793b083a073a453a971a47154715341b3a7a387b7a5a375a175a05475a3547153415041a821a387a375a17575a3b793a973a821a32197402130a397a387a17580737563b54382713271754173417041
private theorem box27679_12_gram61_checked : box27679_12_gram61.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram60_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram61_run (by decide +kernel)

private def box27679_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram60_right.bind (run row27679Orientation.signs 32 0x97b5b7a5b795b5a475a3a453b5719571a47154715341b7a0b4a0b790b4909740a3b9b5a9a475a375a175b084a054805475a3a193a073a453a9719571a471547153717051a9b085a7a387a375a175a854a05475a3a173a073a453a132a971a47154715341a387a375a175a05475a35043a13254715341a821a32185402130321085a7a17575a321303210a3878273a1325471534121303210a897a3975041984097402130a387b08380737563327173417041))).map Grid.toRows)
private def box27679_12_gram62_run0 : Option (Grid 12) := box27679_12_gram62_run0Rows.map Grid.ofRows
private theorem box27679_12_gram62_run0_eq : (box27679_12_gram60_right.bind (run row27679Orientation.signs 32 0x97b5b7a5b795b5a475a3a453b5719571a47154715341b7a0b4a0b790b4909740a3b9b5a9a475a375a175b084a054805475a3a193a073a453a9719571a471547153717051a9b085a7a387a375a175a854a05475a3a173a073a453a132a971a47154715341a387a375a175a05475a35043a13254715341a821a32185402130321085a7a17575a321303210a3878273a1325471534121303210a897a3975041984097402130a387b08380737563327173417041)) = box27679_12_gram62_run0 := by decide +kernel

private def box27679_12_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram62_run0.bind (run row27679Orientation.signs 32 0x97b5b7a5b795b5a475a3a453b5719571a47154715341b7a0b4a0b790b4909740a3b9b5a9a475a375a175b084a054805475a3a193a073a453a9719571a471547153717051a9b085a7a387a375a175a854a05475a3a173a073a453a132a971a47154715341a387a375a175a05475a35043a132))).map Grid.toRows)
private def box27679_12_gram62_run32 : Option (Grid 12) := box27679_12_gram62_run32Rows.map Grid.ofRows
private theorem box27679_12_gram62_run32_eq : (box27679_12_gram62_run0.bind (run row27679Orientation.signs 32 0x97b5b7a5b795b5a475a3a453b5719571a47154715341b7a0b4a0b790b4909740a3b9b5a9a475a375a175b084a054805475a3a193a073a453a9719571a471547153717051a9b085a7a387a375a175a854a05475a3a173a073a453a132a971a47154715341a387a375a175a05475a35043a132)) = box27679_12_gram62_run32 := by decide +kernel

private def box27679_12_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram62_run32.bind (run row27679Orientation.signs 25 0x97b5b7a5b795b5a475a3a453b5719571a47154715341b7a0b4a0b790b4909740a3b9b5a9a475a375a175b084a054805475a3))).map Grid.toRows)
private def box27679_12_gram62_run64 : Option (Grid 12) := box27679_12_gram62_run64Rows.map Grid.ofRows
private theorem box27679_12_gram62_run64_eq : (box27679_12_gram62_run32.bind (run row27679Orientation.signs 25 0x97b5b7a5b795b5a475a3a453b5719571a47154715341b7a0b4a0b790b4909740a3b9b5a9a475a375a175b084a054805475a3)) = box27679_12_gram62_run64 := by decide +kernel

private theorem box27679_12_gram62_run : box27679_12_gram60_right.bind (run row27679Orientation.signs 89 0x97b5b7a5b795b5a475a3a453b5719571a47154715341b7a0b4a0b790b4909740a3b9b5a9a475a375a175b084a054805475a3a193a073a453a9719571a471547153717051a9b085a7a387a375a175a854a05475a3a173a073a453a132a971a47154715341a387a375a175a05475a35043a13254715341a821a32185402130321085a7a17575a321303210a3878273a1325471534121303210a897a3975041984097402130a387b08380737563327173417041) = box27679_12_gram62_run64 :=
  run_from_eq row27679Orientation.signs 32 57 0x97b5b7a5b795b5a475a3a453b5719571a47154715341b7a0b4a0b790b4909740a3b9b5a9a475a375a175b084a054805475a3a193a073a453a9719571a471547153717051a9b085a7a387a375a175a854a05475a3a173a073a453a132a971a47154715341a387a375a175a05475a35043a13254715341a821a32185402130321085a7a17575a321303210a3878273a1325471534121303210a897a3975041984097402130a387b08380737563327173417041 box27679_12_gram62_run0_eq (run_from_eq row27679Orientation.signs 32 25 0x97b5b7a5b795b5a475a3a453b5719571a47154715341b7a0b4a0b790b4909740a3b9b5a9a475a375a175b084a054805475a3a193a073a453a9719571a471547153717051a9b085a7a387a375a175a854a05475a3a173a073a453a132a971a47154715341a387a375a175a05475a35043a132 box27679_12_gram62_run32_eq (box27679_12_gram62_run64_eq))

def box27679_12_gram62 : Tree 12 := .close 89 0x97b5b7a5b795b5a475a3a453b5719571a47154715341b7a0b4a0b790b4909740a3b9b5a9a475a375a175b084a054805475a3a193a073a453a9719571a471547153717051a9b085a7a387a375a175a854a05475a3a173a073a453a132a971a47154715341a387a375a175a05475a35043a13254715341a821a32185402130321085a7a17575a321303210a3878273a1325471534121303210a897a3975041984097402130a387b08380737563327173417041
private theorem box27679_12_gram62_checked : box27679_12_gram62.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram60_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram62_run (by decide +kernel)

def box27679_12_gram60 : Tree 12 := .split 7 0xb384b084b1939143904380434031 1 7 (-124231737193830) box27679_12_gram61 box27679_12_gram62
private theorem box27679_12_gram60_checked : box27679_12_gram60.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram58_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram60_run box27679_12_gram60_left_eq box27679_12_gram60_right_eq box27679_12_gram61_checked box27679_12_gram62_checked

def box27679_12_gram58 : Tree 12 := .split 8 0xa1723210213054718271327197417541 3 4 (136376148638896) box27679_12_gram59 box27679_12_gram60
private theorem box27679_12_gram58_checked : box27679_12_gram58.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram57_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram58_run box27679_12_gram58_left_eq box27679_12_gram58_right_eq box27679_12_gram59_checked box27679_12_gram60_checked

private theorem box27679_12_gram63_run : box27679_12_gram57_right.bind (run row27679Orientation.signs 0 0x0) = box27679_12_gram57_right :=
  run_from_zero row27679Orientation.signs 0 box27679_12_gram57_right

private def box27679_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram57_right 0 0 3 4 (136376148638896) false).map Grid.toRows)
private def box27679_12_gram63_left : Option (Grid 12) := box27679_12_gram63_leftRows.map Grid.ofRows
private theorem box27679_12_gram63_left_eq : splitChild? row27679Orientation.signs box27679_12_gram57_right 0 0 3 4 (136376148638896) false = box27679_12_gram63_left := by decide +kernel

private def box27679_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram57_right 0 0 3 4 (136376148638896) true).map Grid.toRows)
private def box27679_12_gram63_right : Option (Grid 12) := box27679_12_gram63_rightRows.map Grid.ofRows
private theorem box27679_12_gram63_right_eq : splitChild? row27679Orientation.signs box27679_12_gram57_right 0 0 3 4 (136376148638896) true = box27679_12_gram63_right := by decide +kernel

private def box27679_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram63_left.bind (run row27679Orientation.signs 16 0x3210a89754719741984021308073914390438043327175417341704154314031))).map Grid.toRows)
private def box27679_12_gram64_run0 : Option (Grid 12) := box27679_12_gram64_run0Rows.map Grid.ofRows
private theorem box27679_12_gram64_run0_eq : (box27679_12_gram63_left.bind (run row27679Orientation.signs 16 0x3210a89754719741984021308073914390438043327175417341704154314031)) = box27679_12_gram64_run0 := by decide +kernel

private theorem box27679_12_gram64_run : box27679_12_gram63_left.bind (run row27679Orientation.signs 16 0x3210a89754719741984021308073914390438043327175417341704154314031) = box27679_12_gram64_run0 :=
  box27679_12_gram64_run0_eq

private def box27679_12_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram64_run0 0 0 1 7 (-106478359792126) false).map Grid.toRows)
private def box27679_12_gram64_left : Option (Grid 12) := box27679_12_gram64_leftRows.map Grid.ofRows
private theorem box27679_12_gram64_left_eq : splitChild? row27679Orientation.signs box27679_12_gram64_run0 0 0 1 7 (-106478359792126) false = box27679_12_gram64_left := by decide +kernel

private def box27679_12_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram64_run0 0 0 1 7 (-106478359792126) true).map Grid.toRows)
private def box27679_12_gram64_right : Option (Grid 12) := box27679_12_gram64_rightRows.map Grid.ofRows
private theorem box27679_12_gram64_right_eq : splitChild? row27679Orientation.signs box27679_12_gram64_run0 0 0 1 7 (-106478359792126) true = box27679_12_gram64_right := by decide +kernel

private def box27679_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram64_left.bind (run row27679Orientation.signs 24 0x53a7a38773a5a37575a3a821a321a387a17575a3a82121303210a397a387a17582732173756382713271754173415341))).map Grid.toRows)
private def box27679_12_gram65_run0 : Option (Grid 12) := box27679_12_gram65_run0Rows.map Grid.ofRows
private theorem box27679_12_gram65_run0_eq : (box27679_12_gram64_left.bind (run row27679Orientation.signs 24 0x53a7a38773a5a37575a3a821a321a387a17575a3a82121303210a397a387a17582732173756382713271754173415341)) = box27679_12_gram65_run0 := by decide +kernel

private theorem box27679_12_gram65_run : box27679_12_gram64_left.bind (run row27679Orientation.signs 24 0x53a7a38773a5a37575a3a821a321a387a17575a3a82121303210a397a387a17582732173756382713271754173415341) = box27679_12_gram65_run0 :=
  box27679_12_gram65_run0_eq

def box27679_12_gram65 : Tree 12 := .close 24 0x53a7a38773a5a37575a3a821a321a387a17575a3a82121303210a397a387a17582732173756382713271754173415341
private theorem box27679_12_gram65_checked : box27679_12_gram65.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram64_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram65_run (by decide +kernel)

private def box27679_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram64_right.bind (run row27679Orientation.signs 32 0x73a553a7a38773a5a375a854a35475a3a453a4715471534185a7a387a175a174a854a35475a3a453a47154715341854085a7a387a175a17475a3a453504354715341a897a38775a354719840a897a397a387807375639871974173417041))).map Grid.toRows)
private def box27679_12_gram66_run0 : Option (Grid 12) := box27679_12_gram66_run0Rows.map Grid.ofRows
private theorem box27679_12_gram66_run0_eq : (box27679_12_gram64_right.bind (run row27679Orientation.signs 32 0x73a553a7a38773a5a375a854a35475a3a453a4715471534185a7a387a175a174a854a35475a3a453a47154715341854085a7a387a175a17475a3a453504354715341a897a38775a354719840a897a397a387807375639871974173417041)) = box27679_12_gram66_run0 := by decide +kernel

private def box27679_12_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram66_run0.bind (run row27679Orientation.signs 15 0x73a553a7a38773a5a375a854a35475a3a453a4715471534185a7a387a175))).map Grid.toRows)
private def box27679_12_gram66_run32 : Option (Grid 12) := box27679_12_gram66_run32Rows.map Grid.ofRows
private theorem box27679_12_gram66_run32_eq : (box27679_12_gram66_run0.bind (run row27679Orientation.signs 15 0x73a553a7a38773a5a375a854a35475a3a453a4715471534185a7a387a175)) = box27679_12_gram66_run32 := by decide +kernel

private theorem box27679_12_gram66_run : box27679_12_gram64_right.bind (run row27679Orientation.signs 47 0x73a553a7a38773a5a375a854a35475a3a453a4715471534185a7a387a175a174a854a35475a3a453a47154715341854085a7a387a175a17475a3a453504354715341a897a38775a354719840a897a397a387807375639871974173417041) = box27679_12_gram66_run32 :=
  run_from_eq row27679Orientation.signs 32 15 0x73a553a7a38773a5a375a854a35475a3a453a4715471534185a7a387a175a174a854a35475a3a453a47154715341854085a7a387a175a17475a3a453504354715341a897a38775a354719840a897a397a387807375639871974173417041 box27679_12_gram66_run0_eq (box27679_12_gram66_run32_eq)

def box27679_12_gram66 : Tree 12 := .close 47 0x73a553a7a38773a5a375a854a35475a3a453a4715471534185a7a387a175a174a854a35475a3a453a47154715341854085a7a387a175a17475a3a453504354715341a897a38775a354719840a897a397a387807375639871974173417041
private theorem box27679_12_gram66_checked : box27679_12_gram66.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram64_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram66_run (by decide +kernel)

def box27679_12_gram64 : Tree 12 := .split 16 0x3210a89754719741984021308073914390438043327175417341704154314031 1 7 (-106478359792126) box27679_12_gram65 box27679_12_gram66
private theorem box27679_12_gram64_checked : box27679_12_gram64.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram63_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram64_run box27679_12_gram64_left_eq box27679_12_gram64_right_eq box27679_12_gram65_checked box27679_12_gram66_checked

private def box27679_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram63_right.bind (run row27679Orientation.signs 5 0x91439043804373414031))).map Grid.toRows)
private def box27679_12_gram67_run0 : Option (Grid 12) := box27679_12_gram67_run0Rows.map Grid.ofRows
private theorem box27679_12_gram67_run0_eq : (box27679_12_gram63_right.bind (run row27679Orientation.signs 5 0x91439043804373414031)) = box27679_12_gram67_run0 := by decide +kernel

private theorem box27679_12_gram67_run : box27679_12_gram63_right.bind (run row27679Orientation.signs 5 0x91439043804373414031) = box27679_12_gram67_run0 :=
  box27679_12_gram67_run0_eq

private def box27679_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram67_run0 0 0 1 7 (-106478359792126) false).map Grid.toRows)
private def box27679_12_gram67_left : Option (Grid 12) := box27679_12_gram67_leftRows.map Grid.ofRows
private theorem box27679_12_gram67_left_eq : splitChild? row27679Orientation.signs box27679_12_gram67_run0 0 0 1 7 (-106478359792126) false = box27679_12_gram67_left := by decide +kernel

private def box27679_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram67_run0 0 0 1 7 (-106478359792126) true).map Grid.toRows)
private def box27679_12_gram67_right : Option (Grid 12) := box27679_12_gram67_rightRows.map Grid.ofRows
private theorem box27679_12_gram67_right_eq : splitChild? row27679Orientation.signs box27679_12_gram67_run0 0 0 1 7 (-106478359792126) true = box27679_12_gram67_right := by decide +kernel

private def box27679_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram67_left.bind (run row27679Orientation.signs 15 0x5471504175a3a387a08775635471a897a397984097408073754173417041))).map Grid.toRows)
private def box27679_12_gram68_run0 : Option (Grid 12) := box27679_12_gram68_run0Rows.map Grid.ofRows
private theorem box27679_12_gram68_run0_eq : (box27679_12_gram67_left.bind (run row27679Orientation.signs 15 0x5471504175a3a387a08775635471a897a397984097408073754173417041)) = box27679_12_gram68_run0 := by decide +kernel

private theorem box27679_12_gram68_run : box27679_12_gram67_left.bind (run row27679Orientation.signs 15 0x5471504175a3a387a08775635471a897a397984097408073754173417041) = box27679_12_gram68_run0 :=
  box27679_12_gram68_run0_eq

private def box27679_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram68_run0 0 0 3 4 (141183589223324) false).map Grid.toRows)
private def box27679_12_gram68_left : Option (Grid 12) := box27679_12_gram68_leftRows.map Grid.ofRows
private theorem box27679_12_gram68_left_eq : splitChild? row27679Orientation.signs box27679_12_gram68_run0 0 0 3 4 (141183589223324) false = box27679_12_gram68_left := by decide +kernel

private def box27679_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram68_run0 0 0 3 4 (141183589223324) true).map Grid.toRows)
private def box27679_12_gram68_right : Option (Grid 12) := box27679_12_gram68_rightRows.map Grid.ofRows
private theorem box27679_12_gram68_right_eq : splitChild? row27679Orientation.signs box27679_12_gram68_run0 0 0 3 4 (141183589223324) true = box27679_12_gram68_right := by decide +kernel

private def box27679_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram68_left.bind (run row27679Orientation.signs 22 0x73a553a7a387a854a354a47154718540843085a7a175a17475a38073a4537541734153417041504154314031))).map Grid.toRows)
private def box27679_12_gram69_run0 : Option (Grid 12) := box27679_12_gram69_run0Rows.map Grid.ofRows
private theorem box27679_12_gram69_run0_eq : (box27679_12_gram68_left.bind (run row27679Orientation.signs 22 0x73a553a7a387a854a354a47154718540843085a7a175a17475a38073a4537541734153417041504154314031)) = box27679_12_gram69_run0 := by decide +kernel

private theorem box27679_12_gram69_run : box27679_12_gram68_left.bind (run row27679Orientation.signs 22 0x73a553a7a387a854a354a47154718540843085a7a175a17475a38073a4537541734153417041504154314031) = box27679_12_gram69_run0 :=
  box27679_12_gram69_run0_eq

def box27679_12_gram69 : Tree 12 := .close 22 0x73a553a7a387a854a354a47154718540843085a7a175a17475a38073a4537541734153417041504154314031
private theorem box27679_12_gram69_checked : box27679_12_gram69.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram68_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram69_run (by decide +kernel)

private def box27679_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram68_right.bind (run row27679Orientation.signs 32 0x754154808450854085baa8b9b5a995a784a75097a975a87575a3a871957154715341a9b0a4b0a840b540854085a7a387a095a375b084a85475a3a0735043a9719571a47154715341a9b0b490a387a095a175b084a174a854a354a05475a3a973a073a453a9719571a47154715341a321b4908540213085a7a097a387a895a175b084a17475a3a973a473957154719741b4903270984085408430813085a7a897a397a387b08475a3807398439143904380433271734153417041403198408430))).map Grid.toRows)
private def box27679_12_gram70_run0 : Option (Grid 12) := box27679_12_gram70_run0Rows.map Grid.ofRows
private theorem box27679_12_gram70_run0_eq : (box27679_12_gram68_right.bind (run row27679Orientation.signs 32 0x754154808450854085baa8b9b5a995a784a75097a975a87575a3a871957154715341a9b0a4b0a840b540854085a7a387a095a375b084a85475a3a0735043a9719571a47154715341a9b0b490a387a095a175b084a174a854a354a05475a3a973a073a453a9719571a47154715341a321b4908540213085a7a097a387a895a175b084a17475a3a973a473957154719741b4903270984085408430813085a7a897a397a387b08475a3807398439143904380433271734153417041403198408430)) = box27679_12_gram70_run0 := by decide +kernel

private def box27679_12_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram70_run0.bind (run row27679Orientation.signs 32 0x754154808450854085baa8b9b5a995a784a75097a975a87575a3a871957154715341a9b0a4b0a840b540854085a7a387a095a375b084a85475a3a0735043a9719571a47154715341a9b0b490a387a095a175b084a174a854a354a05475a3a973a073a453a9719571a47154715341a321b4908540213085a7a097a387a895a175))).map Grid.toRows)
private def box27679_12_gram70_run32 : Option (Grid 12) := box27679_12_gram70_run32Rows.map Grid.ofRows
private theorem box27679_12_gram70_run32_eq : (box27679_12_gram70_run0.bind (run row27679Orientation.signs 32 0x754154808450854085baa8b9b5a995a784a75097a975a87575a3a871957154715341a9b0a4b0a840b540854085a7a387a095a375b084a85475a3a0735043a9719571a47154715341a9b0b490a387a095a175b084a174a854a354a05475a3a973a073a453a9719571a47154715341a321b4908540213085a7a097a387a895a175)) = box27679_12_gram70_run32 := by decide +kernel

private def box27679_12_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram70_run32.bind (run row27679Orientation.signs 32 0x754154808450854085baa8b9b5a995a784a75097a975a87575a3a871957154715341a9b0a4b0a840b540854085a7a387a095a375b084a85475a3a0735043a971))).map Grid.toRows)
private def box27679_12_gram70_run64 : Option (Grid 12) := box27679_12_gram70_run64Rows.map Grid.ofRows
private theorem box27679_12_gram70_run64_eq : (box27679_12_gram70_run32.bind (run row27679Orientation.signs 32 0x754154808450854085baa8b9b5a995a784a75097a975a87575a3a871957154715341a9b0a4b0a840b540854085a7a387a095a375b084a85475a3a0735043a971)) = box27679_12_gram70_run64 := by decide +kernel

private theorem box27679_12_gram70_run : box27679_12_gram68_right.bind (run row27679Orientation.signs 96 0x754154808450854085baa8b9b5a995a784a75097a975a87575a3a871957154715341a9b0a4b0a840b540854085a7a387a095a375b084a85475a3a0735043a9719571a47154715341a9b0b490a387a095a175b084a174a854a354a05475a3a973a073a453a9719571a47154715341a321b4908540213085a7a097a387a895a175b084a17475a3a973a473957154719741b4903270984085408430813085a7a897a397a387b08475a3807398439143904380433271734153417041403198408430) = box27679_12_gram70_run64 :=
  run_from_eq row27679Orientation.signs 32 64 0x754154808450854085baa8b9b5a995a784a75097a975a87575a3a871957154715341a9b0a4b0a840b540854085a7a387a095a375b084a85475a3a0735043a9719571a47154715341a9b0b490a387a095a175b084a174a854a354a05475a3a973a073a453a9719571a47154715341a321b4908540213085a7a097a387a895a175b084a17475a3a973a473957154719741b4903270984085408430813085a7a897a397a387b08475a3807398439143904380433271734153417041403198408430 box27679_12_gram70_run0_eq (run_from_eq row27679Orientation.signs 32 32 0x754154808450854085baa8b9b5a995a784a75097a975a87575a3a871957154715341a9b0a4b0a840b540854085a7a387a095a375b084a85475a3a0735043a9719571a47154715341a9b0b490a387a095a175b084a174a854a354a05475a3a973a073a453a9719571a47154715341a321b4908540213085a7a097a387a895a175 box27679_12_gram70_run32_eq (box27679_12_gram70_run64_eq))

def box27679_12_gram70 : Tree 12 := .close 96 0x754154808450854085baa8b9b5a995a784a75097a975a87575a3a871957154715341a9b0a4b0a840b540854085a7a387a095a375b084a85475a3a0735043a9719571a47154715341a9b0b490a387a095a175b084a174a854a354a05475a3a973a073a453a9719571a47154715341a321b4908540213085a7a097a387a895a175b084a17475a3a973a473957154719741b4903270984085408430813085a7a897a397a387b08475a3807398439143904380433271734153417041403198408430
private theorem box27679_12_gram70_checked : box27679_12_gram70.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram68_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram70_run (by decide +kernel)

def box27679_12_gram68 : Tree 12 := .split 15 0x5471504175a3a387a08775635471a897a397984097408073754173417041 3 4 (141183589223324) box27679_12_gram69 box27679_12_gram70
private theorem box27679_12_gram68_checked : box27679_12_gram68.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram67_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram68_run box27679_12_gram68_left_eq box27679_12_gram68_right_eq box27679_12_gram69_checked box27679_12_gram70_checked

private def box27679_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram67_right.bind (run row27679Orientation.signs 18 0x50435471a387a08775a3a897a387a8b4a47375639840a397a38780739741734170417031))).map Grid.toRows)
private def box27679_12_gram71_run0 : Option (Grid 12) := box27679_12_gram71_run0Rows.map Grid.ofRows
private theorem box27679_12_gram71_run0_eq : (box27679_12_gram67_right.bind (run row27679Orientation.signs 18 0x50435471a387a08775a3a897a387a8b4a47375639840a397a38780739741734170417031)) = box27679_12_gram71_run0 := by decide +kernel

private theorem box27679_12_gram71_run : box27679_12_gram67_right.bind (run row27679Orientation.signs 18 0x50435471a387a08775a3a897a387a8b4a47375639840a397a38780739741734170417031) = box27679_12_gram71_run0 :=
  box27679_12_gram71_run0_eq

private def box27679_12_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram71_run0 0 0 3 4 (141183589223324) false).map Grid.toRows)
private def box27679_12_gram71_left : Option (Grid 12) := box27679_12_gram71_leftRows.map Grid.ofRows
private theorem box27679_12_gram71_left_eq : splitChild? row27679Orientation.signs box27679_12_gram71_run0 0 0 3 4 (141183589223324) false = box27679_12_gram71_left := by decide +kernel

private def box27679_12_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram71_run0 0 0 3 4 (141183589223324) true).map Grid.toRows)
private def box27679_12_gram71_right : Option (Grid 12) := box27679_12_gram71_rightRows.map Grid.ofRows
private theorem box27679_12_gram71_right_eq : splitChild? row27679Orientation.signs box27679_12_gram71_run0 0 0 3 4 (141183589223324) true = box27679_12_gram71_right := by decide +kernel

private def box27679_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram71_left.bind (run row27679Orientation.signs 32 0xa783a871a8b9a975a375a17575a39571a3715341a9b0a387a187a087a895a095a175b08475a381939873987195718571847154715341a9b0b49085a7a397a387a087a895a095a8b4b08475a3a9738173a453957154719741b490984085408430813085a7a397a097a387a8b4b08475a3a473807398439143904380437541734153417041504154314031))).map Grid.toRows)
private def box27679_12_gram72_run0 : Option (Grid 12) := box27679_12_gram72_run0Rows.map Grid.ofRows
private theorem box27679_12_gram72_run0_eq : (box27679_12_gram71_left.bind (run row27679Orientation.signs 32 0xa783a871a8b9a975a375a17575a39571a3715341a9b0a387a187a087a895a095a175b08475a381939873987195718571847154715341a9b0b49085a7a397a387a087a895a095a8b4b08475a3a9738173a453957154719741b490984085408430813085a7a397a097a387a8b4b08475a3a473807398439143904380437541734153417041504154314031)) = box27679_12_gram72_run0 := by decide +kernel

private def box27679_12_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram72_run0.bind (run row27679Orientation.signs 32 0xa783a871a8b9a975a375a17575a39571a3715341a9b0a387a187a087a895a095a175b08475a381939873987195718571847154715341a9b0b49085a7a397a387a087a895a095a8b4b084))).map Grid.toRows)
private def box27679_12_gram72_run32 : Option (Grid 12) := box27679_12_gram72_run32Rows.map Grid.ofRows
private theorem box27679_12_gram72_run32_eq : (box27679_12_gram72_run0.bind (run row27679Orientation.signs 32 0xa783a871a8b9a975a375a17575a39571a3715341a9b0a387a187a087a895a095a175b08475a381939873987195718571847154715341a9b0b49085a7a397a387a087a895a095a8b4b084)) = box27679_12_gram72_run32 := by decide +kernel

private def box27679_12_gram72_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram72_run32.bind (run row27679Orientation.signs 5 0xa783a871a8b9a975a375))).map Grid.toRows)
private def box27679_12_gram72_run64 : Option (Grid 12) := box27679_12_gram72_run64Rows.map Grid.ofRows
private theorem box27679_12_gram72_run64_eq : (box27679_12_gram72_run32.bind (run row27679Orientation.signs 5 0xa783a871a8b9a975a375)) = box27679_12_gram72_run64 := by decide +kernel

private theorem box27679_12_gram72_run : box27679_12_gram71_left.bind (run row27679Orientation.signs 69 0xa783a871a8b9a975a375a17575a39571a3715341a9b0a387a187a087a895a095a175b08475a381939873987195718571847154715341a9b0b49085a7a397a387a087a895a095a8b4b08475a3a9738173a453957154719741b490984085408430813085a7a397a097a387a8b4b08475a3a473807398439143904380437541734153417041504154314031) = box27679_12_gram72_run64 :=
  run_from_eq row27679Orientation.signs 32 37 0xa783a871a8b9a975a375a17575a39571a3715341a9b0a387a187a087a895a095a175b08475a381939873987195718571847154715341a9b0b49085a7a397a387a087a895a095a8b4b08475a3a9738173a453957154719741b490984085408430813085a7a397a097a387a8b4b08475a3a473807398439143904380437541734153417041504154314031 box27679_12_gram72_run0_eq (run_from_eq row27679Orientation.signs 32 5 0xa783a871a8b9a975a375a17575a39571a3715341a9b0a387a187a087a895a095a175b08475a381939873987195718571847154715341a9b0b49085a7a397a387a087a895a095a8b4b084 box27679_12_gram72_run32_eq (box27679_12_gram72_run64_eq))

def box27679_12_gram72 : Tree 12 := .close 69 0xa783a871a8b9a975a375a17575a39571a3715341a9b0a387a187a087a895a095a175b08475a381939873987195718571847154715341a9b0b49085a7a397a387a087a895a095a8b4b08475a3a9738173a453957154719741b490984085408430813085a7a397a097a387a8b4b08475a3a473807398439143904380437541734153417041504154314031
private theorem box27679_12_gram72_checked : box27679_12_gram72.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram71_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram72_run (by decide +kernel)

private def box27679_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram71_right.bind (run row27679Orientation.signs 32 0xa375a175b084a05475a3a47154715341b490a49084a7a375a175b084a05475a3a871a47154715341a9b0a49084a7a375a175b084a05475a3a47154715341a9b084a7a375a175b084a05475a3a073a453a871a47154715341a375a17575a3a37575a35471a3715341a17575a35471a387a187a895a395a35475a3a4539571857154715341a9b0b490a49085a7a387a087a895a095b08475a3987195718571847154715341a9b085a7a897a397a387a095a8b4b084a17475a3a973a4738173a0739571547197415031b49084308130a397a097a387a8b4b08475a38193b083a473807398439143904380437341534170414031))).map Grid.toRows)
private def box27679_12_gram73_run0 : Option (Grid 12) := box27679_12_gram73_run0Rows.map Grid.ofRows
private theorem box27679_12_gram73_run0_eq : (box27679_12_gram71_right.bind (run row27679Orientation.signs 32 0xa375a175b084a05475a3a47154715341b490a49084a7a375a175b084a05475a3a871a47154715341a9b0a49084a7a375a175b084a05475a3a47154715341a9b084a7a375a175b084a05475a3a073a453a871a47154715341a375a17575a3a37575a35471a3715341a17575a35471a387a187a895a395a35475a3a4539571857154715341a9b0b490a49085a7a387a087a895a095b08475a3987195718571847154715341a9b085a7a897a397a387a095a8b4b084a17475a3a973a4738173a0739571547197415031b49084308130a397a097a387a8b4b08475a38193b083a473807398439143904380437341534170414031)) = box27679_12_gram73_run0 := by decide +kernel

private def box27679_12_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram73_run0.bind (run row27679Orientation.signs 32 0xa375a175b084a05475a3a47154715341b490a49084a7a375a175b084a05475a3a871a47154715341a9b0a49084a7a375a175b084a05475a3a47154715341a9b084a7a375a175b084a05475a3a073a453a871a47154715341a375a17575a3a37575a35471a3715341a17575a35471a387a187a895a395a35475a3a4539571857154715341a9b0b490a49085a7a387a087a895a095b08475a3987195718571847154715341a9b085a7a897a397a387a095a8b4))).map Grid.toRows)
private def box27679_12_gram73_run32 : Option (Grid 12) := box27679_12_gram73_run32Rows.map Grid.ofRows
private theorem box27679_12_gram73_run32_eq : (box27679_12_gram73_run0.bind (run row27679Orientation.signs 32 0xa375a175b084a05475a3a47154715341b490a49084a7a375a175b084a05475a3a871a47154715341a9b0a49084a7a375a175b084a05475a3a47154715341a9b084a7a375a175b084a05475a3a073a453a871a47154715341a375a17575a3a37575a35471a3715341a17575a35471a387a187a895a395a35475a3a4539571857154715341a9b0b490a49085a7a387a087a895a095b08475a3987195718571847154715341a9b085a7a897a397a387a095a8b4)) = box27679_12_gram73_run32 := by decide +kernel

private def box27679_12_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram73_run32.bind (run row27679Orientation.signs 32 0xa375a175b084a05475a3a47154715341b490a49084a7a375a175b084a05475a3a871a47154715341a9b0a49084a7a375a175b084a05475a3a47154715341a9b084a7a375a175b084a05475a3a073a453a871a47154715341a375a17575a3a37575a35471a3715341a17575a35471a387a187))).map Grid.toRows)
private def box27679_12_gram73_run64 : Option (Grid 12) := box27679_12_gram73_run64Rows.map Grid.ofRows
private theorem box27679_12_gram73_run64_eq : (box27679_12_gram73_run32.bind (run row27679Orientation.signs 32 0xa375a175b084a05475a3a47154715341b490a49084a7a375a175b084a05475a3a871a47154715341a9b0a49084a7a375a175b084a05475a3a47154715341a9b084a7a375a175b084a05475a3a073a453a871a47154715341a375a17575a3a37575a35471a3715341a17575a35471a387a187)) = box27679_12_gram73_run64 := by decide +kernel

private def box27679_12_gram73_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram73_run64.bind (run row27679Orientation.signs 25 0xa375a175b084a05475a3a47154715341b490a49084a7a375a175b084a05475a3a871a47154715341a9b0a49084a7a375a175))).map Grid.toRows)
private def box27679_12_gram73_run96 : Option (Grid 12) := box27679_12_gram73_run96Rows.map Grid.ofRows
private theorem box27679_12_gram73_run96_eq : (box27679_12_gram73_run64.bind (run row27679Orientation.signs 25 0xa375a175b084a05475a3a47154715341b490a49084a7a375a175b084a05475a3a871a47154715341a9b0a49084a7a375a175)) = box27679_12_gram73_run96 := by decide +kernel

private theorem box27679_12_gram73_run : box27679_12_gram71_right.bind (run row27679Orientation.signs 121 0xa375a175b084a05475a3a47154715341b490a49084a7a375a175b084a05475a3a871a47154715341a9b0a49084a7a375a175b084a05475a3a47154715341a9b084a7a375a175b084a05475a3a073a453a871a47154715341a375a17575a3a37575a35471a3715341a17575a35471a387a187a895a395a35475a3a4539571857154715341a9b0b490a49085a7a387a087a895a095b08475a3987195718571847154715341a9b085a7a897a397a387a095a8b4b084a17475a3a973a4738173a0739571547197415031b49084308130a397a097a387a8b4b08475a38193b083a473807398439143904380437341534170414031) = box27679_12_gram73_run96 :=
  run_from_eq row27679Orientation.signs 32 89 0xa375a175b084a05475a3a47154715341b490a49084a7a375a175b084a05475a3a871a47154715341a9b0a49084a7a375a175b084a05475a3a47154715341a9b084a7a375a175b084a05475a3a073a453a871a47154715341a375a17575a3a37575a35471a3715341a17575a35471a387a187a895a395a35475a3a4539571857154715341a9b0b490a49085a7a387a087a895a095b08475a3987195718571847154715341a9b085a7a897a397a387a095a8b4b084a17475a3a973a4738173a0739571547197415031b49084308130a397a097a387a8b4b08475a38193b083a473807398439143904380437341534170414031 box27679_12_gram73_run0_eq (run_from_eq row27679Orientation.signs 32 57 0xa375a175b084a05475a3a47154715341b490a49084a7a375a175b084a05475a3a871a47154715341a9b0a49084a7a375a175b084a05475a3a47154715341a9b084a7a375a175b084a05475a3a073a453a871a47154715341a375a17575a3a37575a35471a3715341a17575a35471a387a187a895a395a35475a3a4539571857154715341a9b0b490a49085a7a387a087a895a095b08475a3987195718571847154715341a9b085a7a897a397a387a095a8b4 box27679_12_gram73_run32_eq (run_from_eq row27679Orientation.signs 32 25 0xa375a175b084a05475a3a47154715341b490a49084a7a375a175b084a05475a3a871a47154715341a9b0a49084a7a375a175b084a05475a3a47154715341a9b084a7a375a175b084a05475a3a073a453a871a47154715341a375a17575a3a37575a35471a3715341a17575a35471a387a187 box27679_12_gram73_run64_eq (box27679_12_gram73_run96_eq)))

private def box27679_12_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram73_run96 0 0 1 7 (-102040015441700) false).map Grid.toRows)
private def box27679_12_gram73_left : Option (Grid 12) := box27679_12_gram73_leftRows.map Grid.ofRows
private theorem box27679_12_gram73_left_eq : splitChild? row27679Orientation.signs box27679_12_gram73_run96 0 0 1 7 (-102040015441700) false = box27679_12_gram73_left := by decide +kernel

private def box27679_12_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram73_run96 0 0 1 7 (-102040015441700) true).map Grid.toRows)
private def box27679_12_gram73_right : Option (Grid 12) := box27679_12_gram73_rightRows.map Grid.ofRows
private theorem box27679_12_gram73_right_eq : splitChild? row27679Orientation.signs box27679_12_gram73_run96 0 0 1 7 (-102040015441700) true = box27679_12_gram73_right := by decide +kernel

private def box27679_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram73_left.bind (run row27679Orientation.signs 13 0xa3b9a9b8b398a975a37575a3a873987395715371974175417341))).map Grid.toRows)
private def box27679_12_gram74_run0 : Option (Grid 12) := box27679_12_gram74_run0Rows.map Grid.ofRows
private theorem box27679_12_gram74_run0_eq : (box27679_12_gram73_left.bind (run row27679Orientation.signs 13 0xa3b9a9b8b398a975a37575a3a873987395715371974175417341)) = box27679_12_gram74_run0 := by decide +kernel

private theorem box27679_12_gram74_run : box27679_12_gram73_left.bind (run row27679Orientation.signs 13 0xa3b9a9b8b398a975a37575a3a873987395715371974175417341) = box27679_12_gram74_run0 :=
  box27679_12_gram74_run0_eq

def box27679_12_gram74 : Tree 12 := .close 13 0xa3b9a9b8b398a975a37575a3a873987395715371974175417341
private theorem box27679_12_gram74_checked : box27679_12_gram74.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram73_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram74_run (by decide +kernel)

private def box27679_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram73_right.bind (run row27679Orientation.signs 12 0xa781a871a8b9a17575a381939873a971537197417341a9b0))).map Grid.toRows)
private def box27679_12_gram75_run0 : Option (Grid 12) := box27679_12_gram75_run0Rows.map Grid.ofRows
private theorem box27679_12_gram75_run0_eq : (box27679_12_gram73_right.bind (run row27679Orientation.signs 12 0xa781a871a8b9a17575a381939873a971537197417341a9b0)) = box27679_12_gram75_run0 := by decide +kernel

private theorem box27679_12_gram75_run : box27679_12_gram73_right.bind (run row27679Orientation.signs 12 0xa781a871a8b9a17575a381939873a971537197417341a9b0) = box27679_12_gram75_run0 :=
  box27679_12_gram75_run0_eq

def box27679_12_gram75 : Tree 12 := .close 12 0xa781a871a8b9a17575a381939873a971537197417341a9b0
private theorem box27679_12_gram75_checked : box27679_12_gram75.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram73_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram75_run (by decide +kernel)

def box27679_12_gram73 : Tree 12 := .split 121 0xa375a175b084a05475a3a47154715341b490a49084a7a375a175b084a05475a3a871a47154715341a9b0a49084a7a375a175b084a05475a3a47154715341a9b084a7a375a175b084a05475a3a073a453a871a47154715341a375a17575a3a37575a35471a3715341a17575a35471a387a187a895a395a35475a3a4539571857154715341a9b0b490a49085a7a387a087a895a095b08475a3987195718571847154715341a9b085a7a897a397a387a095a8b4b084a17475a3a973a4738173a0739571547197415031b49084308130a397a097a387a8b4b08475a38193b083a473807398439143904380437341534170414031 1 7 (-102040015441700) box27679_12_gram74 box27679_12_gram75
private theorem box27679_12_gram73_checked : box27679_12_gram73.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram71_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram73_run box27679_12_gram73_left_eq box27679_12_gram73_right_eq box27679_12_gram74_checked box27679_12_gram75_checked

def box27679_12_gram71 : Tree 12 := .split 18 0x50435471a387a08775a3a897a387a8b4a47375639840a397a38780739741734170417031 3 4 (141183589223324) box27679_12_gram72 box27679_12_gram73
private theorem box27679_12_gram71_checked : box27679_12_gram71.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram67_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram71_run box27679_12_gram71_left_eq box27679_12_gram71_right_eq box27679_12_gram72_checked box27679_12_gram73_checked

def box27679_12_gram67 : Tree 12 := .split 5 0x91439043804373414031 1 7 (-106478359792126) box27679_12_gram68 box27679_12_gram71
private theorem box27679_12_gram67_checked : box27679_12_gram67.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram63_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram67_run box27679_12_gram67_left_eq box27679_12_gram67_right_eq box27679_12_gram68_checked box27679_12_gram71_checked

def box27679_12_gram63 : Tree 12 := .split 0 0x0 3 4 (136376148638896) box27679_12_gram64 box27679_12_gram67
private theorem box27679_12_gram63_checked : box27679_12_gram63.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram57_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram63_run box27679_12_gram63_left_eq box27679_12_gram63_right_eq box27679_12_gram64_checked box27679_12_gram67_checked

def box27679_12_gram57 : Tree 12 := .split 2 0x75415431 1 7 (-115355048492978) box27679_12_gram58 box27679_12_gram63
theorem box27679_12_gram57_checked : box27679_12_gram57.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram56_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram57_run box27679_12_gram57_left_eq box27679_12_gram57_right_eq box27679_12_gram58_checked box27679_12_gram63_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
