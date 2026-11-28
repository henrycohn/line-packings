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
private def box27679_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram56_left.bind (run row27679Orientation.signs 2 0x75415431))).map Grid.toRows)
private def box27679_11_gram57_run0 : Option (Grid 12) := box27679_11_gram57_run0Rows.map Grid.ofRows
private theorem box27679_11_gram57_run0_eq : (box27679_11_gram56_left.bind (run row27679Orientation.signs 2 0x75415431)) = box27679_11_gram57_run0 := by decide +kernel

private theorem box27679_11_gram57_run : box27679_11_gram56_left.bind (run row27679Orientation.signs 2 0x75415431) = box27679_11_gram57_run0 :=
  box27679_11_gram57_run0_eq

private def box27679_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram57_run0 0 0 1 7 (-116294271945729) false).map Grid.toRows)
private def box27679_11_gram57_left : Option (Grid 12) := box27679_11_gram57_leftRows.map Grid.ofRows
private theorem box27679_11_gram57_left_eq : splitChild? row27679Orientation.signs box27679_11_gram57_run0 0 0 1 7 (-116294271945729) false = box27679_11_gram57_left := by decide +kernel

private def box27679_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram57_run0 0 0 1 7 (-116294271945729) true).map Grid.toRows)
private def box27679_11_gram57_right : Option (Grid 12) := box27679_11_gram57_rightRows.map Grid.ofRows
private theorem box27679_11_gram57_right_eq : splitChild? row27679Orientation.signs box27679_11_gram57_run0 0 0 1 7 (-116294271945729) true = box27679_11_gram57_right := by decide +kernel

private def box27679_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram57_left.bind (run row27679Orientation.signs 7 0x3210217354718271974175417341))).map Grid.toRows)
private def box27679_11_gram58_run0 : Option (Grid 12) := box27679_11_gram58_run0Rows.map Grid.ofRows
private theorem box27679_11_gram58_run0_eq : (box27679_11_gram57_left.bind (run row27679Orientation.signs 7 0x3210217354718271974175417341)) = box27679_11_gram58_run0 := by decide +kernel

private theorem box27679_11_gram58_run : box27679_11_gram57_left.bind (run row27679Orientation.signs 7 0x3210217354718271974175417341) = box27679_11_gram58_run0 :=
  box27679_11_gram58_run0_eq

private def box27679_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram58_run0 0 0 3 4 (136561340525120) false).map Grid.toRows)
private def box27679_11_gram58_left : Option (Grid 12) := box27679_11_gram58_leftRows.map Grid.ofRows
private theorem box27679_11_gram58_left_eq : splitChild? row27679Orientation.signs box27679_11_gram58_run0 0 0 3 4 (136561340525120) false = box27679_11_gram58_left := by decide +kernel

private def box27679_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram58_run0 0 0 3 4 (136561340525120) true).map Grid.toRows)
private def box27679_11_gram58_right : Option (Grid 12) := box27679_11_gram58_rightRows.map Grid.ofRows
private theorem box27679_11_gram58_right_eq : splitChild? row27679Orientation.signs box27679_11_gram58_run0 0 0 3 4 (136561340525120) true = box27679_11_gram58_right := by decide +kernel

private def box27679_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram58_left.bind (run row27679Orientation.signs 31 0xa38773a5a375a854735475a3547185a753a7a38773a5a37575a35341a82121303210a387a354a4715471a8212130a397a175756332717541734153415431))).map Grid.toRows)
private def box27679_11_gram59_run0 : Option (Grid 12) := box27679_11_gram59_run0Rows.map Grid.ofRows
private theorem box27679_11_gram59_run0_eq : (box27679_11_gram58_left.bind (run row27679Orientation.signs 31 0xa38773a5a375a854735475a3547185a753a7a38773a5a37575a35341a82121303210a387a354a4715471a8212130a397a175756332717541734153415431)) = box27679_11_gram59_run0 := by decide +kernel

private theorem box27679_11_gram59_run : box27679_11_gram58_left.bind (run row27679Orientation.signs 31 0xa38773a5a375a854735475a3547185a753a7a38773a5a37575a35341a82121303210a387a354a4715471a8212130a397a175756332717541734153415431) = box27679_11_gram59_run0 :=
  box27679_11_gram59_run0_eq

def box27679_11_gram59 : Tree 12 := .close 31 0xa38773a5a375a854735475a3547185a753a7a38773a5a37575a35341a82121303210a387a354a4715471a8212130a397a175756332717541734153415431
private theorem box27679_11_gram59_checked : box27679_11_gram59.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram58_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram59_run (by decide +kernel)

private def box27679_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram58_right.bind (run row27679Orientation.signs 15 0x5341a897984097402130b384b08480739143904380433271734170414031))).map Grid.toRows)
private def box27679_11_gram60_run0 : Option (Grid 12) := box27679_11_gram60_run0Rows.map Grid.ofRows
private theorem box27679_11_gram60_run0_eq : (box27679_11_gram58_right.bind (run row27679Orientation.signs 15 0x5341a897984097402130b384b08480739143904380433271734170414031)) = box27679_11_gram60_run0 := by decide +kernel

private theorem box27679_11_gram60_run : box27679_11_gram58_right.bind (run row27679Orientation.signs 15 0x5341a897984097402130b384b08480739143904380433271734170414031) = box27679_11_gram60_run0 :=
  box27679_11_gram60_run0_eq

private def box27679_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram60_run0 0 0 1 7 (-125374102099792) false).map Grid.toRows)
private def box27679_11_gram60_left : Option (Grid 12) := box27679_11_gram60_leftRows.map Grid.ofRows
private theorem box27679_11_gram60_left_eq : splitChild? row27679Orientation.signs box27679_11_gram60_run0 0 0 1 7 (-125374102099792) false = box27679_11_gram60_left := by decide +kernel

private def box27679_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram60_run0 0 0 1 7 (-125374102099792) true).map Grid.toRows)
private def box27679_11_gram60_right : Option (Grid 12) := box27679_11_gram60_rightRows.map Grid.ofRows
private theorem box27679_11_gram60_right_eq : splitChild? row27679Orientation.signs box27679_11_gram60_run0 0 0 1 7 (-125374102099792) true = box27679_11_gram60_right := by decide +kernel

private def box27679_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram60_left.bind (run row27679Orientation.signs 32 0x90baa0b9b0a9b0a7a054b793b083a073a453a971a47154717051a9b075bab3a7a387a375a175a05475a3b793a973a073a453b5435043a172a47154715341a821a32197402130321075baa397a387a175b793b08380737563b543a172a072547132719741754173417041))).map Grid.toRows)
private def box27679_11_gram61_run0 : Option (Grid 12) := box27679_11_gram61_run0Rows.map Grid.ofRows
private theorem box27679_11_gram61_run0_eq : (box27679_11_gram60_left.bind (run row27679Orientation.signs 32 0x90baa0b9b0a9b0a7a054b793b083a073a453a971a47154717051a9b075bab3a7a387a375a175a05475a3b793a973a073a453b5435043a172a47154715341a821a32197402130321075baa397a387a175b793b08380737563b543a172a072547132719741754173417041)) = box27679_11_gram61_run0 := by decide +kernel

private def box27679_11_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram61_run0.bind (run row27679Orientation.signs 21 0x90baa0b9b0a9b0a7a054b793b083a073a453a971a47154717051a9b075bab3a7a387a375a175a05475a3))).map Grid.toRows)
private def box27679_11_gram61_run32 : Option (Grid 12) := box27679_11_gram61_run32Rows.map Grid.ofRows
private theorem box27679_11_gram61_run32_eq : (box27679_11_gram61_run0.bind (run row27679Orientation.signs 21 0x90baa0b9b0a9b0a7a054b793b083a073a453a971a47154717051a9b075bab3a7a387a375a175a05475a3)) = box27679_11_gram61_run32 := by decide +kernel

private theorem box27679_11_gram61_run : box27679_11_gram60_left.bind (run row27679Orientation.signs 53 0x90baa0b9b0a9b0a7a054b793b083a073a453a971a47154717051a9b075bab3a7a387a375a175a05475a3b793a973a073a453b5435043a172a47154715341a821a32197402130321075baa397a387a175b793b08380737563b543a172a072547132719741754173417041) = box27679_11_gram61_run32 :=
  run_from_eq row27679Orientation.signs 32 21 0x90baa0b9b0a9b0a7a054b793b083a073a453a971a47154717051a9b075bab3a7a387a375a175a05475a3b793a973a073a453b5435043a172a47154715341a821a32197402130321075baa397a387a175b793b08380737563b543a172a072547132719741754173417041 box27679_11_gram61_run0_eq (box27679_11_gram61_run32_eq)

def box27679_11_gram61 : Tree 12 := .close 53 0x90baa0b9b0a9b0a7a054b793b083a073a453a971a47154717051a9b075bab3a7a387a375a175a05475a3b793a973a073a453b5435043a172a47154715341a821a32197402130321075baa397a387a175b793b08380737563b543a172a072547132719741754173417041
private theorem box27679_11_gram61_checked : box27679_11_gram61.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram60_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram61_run (by decide +kernel)

private def box27679_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram60_right.bind (run row27679Orientation.signs 32 0x40a5a475a0b4b0a4a05475a3b083a073a4538053a4715471503185a7b3a753a7a387b7a5a375a175a174a85475a3a453b543a471547185a753a7a387a37575a3a821a321854021303210a387a087a17575a3a13250412130321075baa897a397a387b793b5439840974080735471327173417041))).map Grid.toRows)
private def box27679_11_gram62_run0 : Option (Grid 12) := box27679_11_gram62_run0Rows.map Grid.ofRows
private theorem box27679_11_gram62_run0_eq : (box27679_11_gram60_right.bind (run row27679Orientation.signs 32 0x40a5a475a0b4b0a4a05475a3b083a073a4538053a4715471503185a7b3a753a7a387b7a5a375a175a174a85475a3a453b543a471547185a753a7a387a37575a3a821a321854021303210a387a087a17575a3a13250412130321075baa897a397a387b793b5439840974080735471327173417041)) = box27679_11_gram62_run0 := by decide +kernel

private def box27679_11_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram62_run0.bind (run row27679Orientation.signs 26 0x40a5a475a0b4b0a4a05475a3b083a073a4538053a4715471503185a7b3a753a7a387b7a5a375a175a174a85475a3a453b543a471))).map Grid.toRows)
private def box27679_11_gram62_run32 : Option (Grid 12) := box27679_11_gram62_run32Rows.map Grid.ofRows
private theorem box27679_11_gram62_run32_eq : (box27679_11_gram62_run0.bind (run row27679Orientation.signs 26 0x40a5a475a0b4b0a4a05475a3b083a073a4538053a4715471503185a7b3a753a7a387b7a5a375a175a174a85475a3a453b543a471)) = box27679_11_gram62_run32 := by decide +kernel

private theorem box27679_11_gram62_run : box27679_11_gram60_right.bind (run row27679Orientation.signs 58 0x40a5a475a0b4b0a4a05475a3b083a073a4538053a4715471503185a7b3a753a7a387b7a5a375a175a174a85475a3a453b543a471547185a753a7a387a37575a3a821a321854021303210a387a087a17575a3a13250412130321075baa897a397a387b793b5439840974080735471327173417041) = box27679_11_gram62_run32 :=
  run_from_eq row27679Orientation.signs 32 26 0x40a5a475a0b4b0a4a05475a3b083a073a4538053a4715471503185a7b3a753a7a387b7a5a375a175a174a85475a3a453b543a471547185a753a7a387a37575a3a821a321854021303210a387a087a17575a3a13250412130321075baa897a397a387b793b5439840974080735471327173417041 box27679_11_gram62_run0_eq (box27679_11_gram62_run32_eq)

def box27679_11_gram62 : Tree 12 := .close 58 0x40a5a475a0b4b0a4a05475a3b083a073a4538053a4715471503185a7b3a753a7a387b7a5a375a175a174a85475a3a453b543a471547185a753a7a387a37575a3a821a321854021303210a387a087a17575a3a13250412130321075baa897a397a387b793b5439840974080735471327173417041
private theorem box27679_11_gram62_checked : box27679_11_gram62.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram60_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram62_run (by decide +kernel)

def box27679_11_gram60 : Tree 12 := .split 15 0x5341a897984097402130b384b08480739143904380433271734170414031 1 7 (-125374102099792) box27679_11_gram61 box27679_11_gram62
private theorem box27679_11_gram60_checked : box27679_11_gram60.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram58_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram60_run box27679_11_gram60_left_eq box27679_11_gram60_right_eq box27679_11_gram61_checked box27679_11_gram62_checked

def box27679_11_gram58 : Tree 12 := .split 7 0x3210217354718271974175417341 3 4 (136561340525120) box27679_11_gram59 box27679_11_gram60
private theorem box27679_11_gram58_checked : box27679_11_gram58.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram57_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram58_run box27679_11_gram58_left_eq box27679_11_gram58_right_eq box27679_11_gram59_checked box27679_11_gram60_checked

private theorem box27679_11_gram63_run : box27679_11_gram57_right.bind (run row27679Orientation.signs 0 0x0) = box27679_11_gram57_right :=
  run_from_zero row27679Orientation.signs 0 box27679_11_gram57_right

private def box27679_11_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram57_right 0 0 3 4 (136561340525120) false).map Grid.toRows)
private def box27679_11_gram63_left : Option (Grid 12) := box27679_11_gram63_leftRows.map Grid.ofRows
private theorem box27679_11_gram63_left_eq : splitChild? row27679Orientation.signs box27679_11_gram57_right 0 0 3 4 (136561340525120) false = box27679_11_gram63_left := by decide +kernel

private def box27679_11_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram57_right 0 0 3 4 (136561340525120) true).map Grid.toRows)
private def box27679_11_gram63_right : Option (Grid 12) := box27679_11_gram63_rightRows.map Grid.ofRows
private theorem box27679_11_gram63_right_eq : splitChild? row27679Orientation.signs box27679_11_gram57_right 0 0 3 4 (136561340525120) true = box27679_11_gram63_right := by decide +kernel

private def box27679_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram63_left.bind (run row27679Orientation.signs 17 0x53413210a89754719741984021308073914390438043327175417341704154314031))).map Grid.toRows)
private def box27679_11_gram64_run0 : Option (Grid 12) := box27679_11_gram64_run0Rows.map Grid.ofRows
private theorem box27679_11_gram64_run0_eq : (box27679_11_gram63_left.bind (run row27679Orientation.signs 17 0x53413210a89754719741984021308073914390438043327175417341704154314031)) = box27679_11_gram64_run0 := by decide +kernel

private theorem box27679_11_gram64_run : box27679_11_gram63_left.bind (run row27679Orientation.signs 17 0x53413210a89754719741984021308073914390438043327175417341704154314031) = box27679_11_gram64_run0 :=
  box27679_11_gram64_run0_eq

private def box27679_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram64_run0 0 0 1 7 (-107214441791666) false).map Grid.toRows)
private def box27679_11_gram64_left : Option (Grid 12) := box27679_11_gram64_leftRows.map Grid.ofRows
private theorem box27679_11_gram64_left_eq : splitChild? row27679Orientation.signs box27679_11_gram64_run0 0 0 1 7 (-107214441791666) false = box27679_11_gram64_left := by decide +kernel

private def box27679_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram64_run0 0 0 1 7 (-107214441791666) true).map Grid.toRows)
private def box27679_11_gram64_right : Option (Grid 12) := box27679_11_gram64_rightRows.map Grid.ofRows
private theorem box27679_11_gram64_right_eq : splitChild? row27679Orientation.signs box27679_11_gram64_run0 0 0 1 7 (-107214441791666) true = box27679_11_gram64_right := by decide +kernel

private def box27679_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram64_left.bind (run row27679Orientation.signs 24 0xa38773a5a37575a3a821a321a387a17575a35341a82121303210a397a387a17582732173756354718271327175417341))).map Grid.toRows)
private def box27679_11_gram65_run0 : Option (Grid 12) := box27679_11_gram65_run0Rows.map Grid.ofRows
private theorem box27679_11_gram65_run0_eq : (box27679_11_gram64_left.bind (run row27679Orientation.signs 24 0xa38773a5a37575a3a821a321a387a17575a35341a82121303210a397a387a17582732173756354718271327175417341)) = box27679_11_gram65_run0 := by decide +kernel

private theorem box27679_11_gram65_run : box27679_11_gram64_left.bind (run row27679Orientation.signs 24 0xa38773a5a37575a3a821a321a387a17575a35341a82121303210a397a387a17582732173756354718271327175417341) = box27679_11_gram65_run0 :=
  box27679_11_gram65_run0_eq

def box27679_11_gram65 : Tree 12 := .close 24 0xa38773a5a37575a3a821a321a387a17575a35341a82121303210a397a387a17582732173756354718271327175417341
private theorem box27679_11_gram65_checked : box27679_11_gram65.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram64_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram65_run (by decide +kernel)

private def box27679_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram64_right.bind (run row27679Orientation.signs 32 0x53a7a38773a5a375a854a35475a3a453a47154715341854085a7a387a175a174a35475a3a4535043a471847154715341a821a32121303210a387a17575a3819398402130a897a397a38782738073756354713271974173417041))).map Grid.toRows)
private def box27679_11_gram66_run0 : Option (Grid 12) := box27679_11_gram66_run0Rows.map Grid.ofRows
private theorem box27679_11_gram66_run0_eq : (box27679_11_gram64_right.bind (run row27679Orientation.signs 32 0x53a7a38773a5a375a854a35475a3a453a47154715341854085a7a387a175a174a35475a3a4535043a471847154715341a821a32121303210a387a17575a3819398402130a897a397a38782738073756354713271974173417041)) = box27679_11_gram66_run0 := by decide +kernel

private def box27679_11_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram66_run0.bind (run row27679Orientation.signs 13 0x53a7a38773a5a375a854a35475a3a453a47154715341854085a7))).map Grid.toRows)
private def box27679_11_gram66_run32 : Option (Grid 12) := box27679_11_gram66_run32Rows.map Grid.ofRows
private theorem box27679_11_gram66_run32_eq : (box27679_11_gram66_run0.bind (run row27679Orientation.signs 13 0x53a7a38773a5a375a854a35475a3a453a47154715341854085a7)) = box27679_11_gram66_run32 := by decide +kernel

private theorem box27679_11_gram66_run : box27679_11_gram64_right.bind (run row27679Orientation.signs 45 0x53a7a38773a5a375a854a35475a3a453a47154715341854085a7a387a175a174a35475a3a4535043a471847154715341a821a32121303210a387a17575a3819398402130a897a397a38782738073756354713271974173417041) = box27679_11_gram66_run32 :=
  run_from_eq row27679Orientation.signs 32 13 0x53a7a38773a5a375a854a35475a3a453a47154715341854085a7a387a175a174a35475a3a4535043a471847154715341a821a32121303210a387a17575a3819398402130a897a397a38782738073756354713271974173417041 box27679_11_gram66_run0_eq (box27679_11_gram66_run32_eq)

def box27679_11_gram66 : Tree 12 := .close 45 0x53a7a38773a5a375a854a35475a3a453a47154715341854085a7a387a175a174a35475a3a4535043a471847154715341a821a32121303210a387a17575a3819398402130a897a397a38782738073756354713271974173417041
private theorem box27679_11_gram66_checked : box27679_11_gram66.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram64_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram66_run (by decide +kernel)

def box27679_11_gram64 : Tree 12 := .split 17 0x53413210a89754719741984021308073914390438043327175417341704154314031 1 7 (-107214441791666) box27679_11_gram65 box27679_11_gram66
private theorem box27679_11_gram64_checked : box27679_11_gram64.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram63_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram64_run box27679_11_gram64_left_eq box27679_11_gram64_right_eq box27679_11_gram65_checked box27679_11_gram66_checked

private def box27679_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram63_right.bind (run row27679Orientation.signs 5 0x91439043804373414031))).map Grid.toRows)
private def box27679_11_gram67_run0 : Option (Grid 12) := box27679_11_gram67_run0Rows.map Grid.ofRows
private theorem box27679_11_gram67_run0_eq : (box27679_11_gram63_right.bind (run row27679Orientation.signs 5 0x91439043804373414031)) = box27679_11_gram67_run0 := by decide +kernel

private theorem box27679_11_gram67_run : box27679_11_gram63_right.bind (run row27679Orientation.signs 5 0x91439043804373414031) = box27679_11_gram67_run0 :=
  box27679_11_gram67_run0_eq

private def box27679_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram67_run0 0 0 1 7 (-107214441791666) false).map Grid.toRows)
private def box27679_11_gram67_left : Option (Grid 12) := box27679_11_gram67_leftRows.map Grid.ofRows
private theorem box27679_11_gram67_left_eq : splitChild? row27679Orientation.signs box27679_11_gram67_run0 0 0 1 7 (-107214441791666) false = box27679_11_gram67_left := by decide +kernel

private def box27679_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram67_run0 0 0 1 7 (-107214441791666) true).map Grid.toRows)
private def box27679_11_gram67_right : Option (Grid 12) := box27679_11_gram67_rightRows.map Grid.ofRows
private theorem box27679_11_gram67_right_eq : splitChild? row27679Orientation.signs box27679_11_gram67_run0 0 0 1 7 (-107214441791666) true = box27679_11_gram67_right := by decide +kernel

private def box27679_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram67_left.bind (run row27679Orientation.signs 32 0x984098baa8b9a9b8a87598758475a854805475a385739853a9719571547153719740854085a7a375a17575a35471705153415041a387a375a854a35475a3a453a471547185a7a387a175a854a35475a3a47154715341854085a7a387a175a174a35475a3a4535043a4715471a821a32121303210a17575a382737563a132a38721303210a8975341984097402130a39780735471827132719741754173417041))).map Grid.toRows)
private def box27679_11_gram68_run0 : Option (Grid 12) := box27679_11_gram68_run0Rows.map Grid.ofRows
private theorem box27679_11_gram68_run0_eq : (box27679_11_gram67_left.bind (run row27679Orientation.signs 32 0x984098baa8b9a9b8a87598758475a854805475a385739853a9719571547153719740854085a7a375a17575a35471705153415041a387a375a854a35475a3a453a471547185a7a387a175a854a35475a3a47154715341854085a7a387a175a174a35475a3a4535043a4715471a821a32121303210a17575a382737563a132a38721303210a8975341984097402130a39780735471827132719741754173417041)) = box27679_11_gram68_run0 := by decide +kernel

private def box27679_11_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram68_run0.bind (run row27679Orientation.signs 32 0x984098baa8b9a9b8a87598758475a854805475a385739853a9719571547153719740854085a7a375a17575a35471705153415041a387a375a854a35475a3a453a471547185a7a387a175a854a35475a3a47154715341854085a7a387a175a174))).map Grid.toRows)
private def box27679_11_gram68_run32 : Option (Grid 12) := box27679_11_gram68_run32Rows.map Grid.ofRows
private theorem box27679_11_gram68_run32_eq : (box27679_11_gram68_run0.bind (run row27679Orientation.signs 32 0x984098baa8b9a9b8a87598758475a854805475a385739853a9719571547153719740854085a7a375a17575a35471705153415041a387a375a854a35475a3a453a471547185a7a387a175a854a35475a3a47154715341854085a7a387a175a174)) = box27679_11_gram68_run32 := by decide +kernel

private def box27679_11_gram68_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram68_run32.bind (run row27679Orientation.signs 16 0x984098baa8b9a9b8a87598758475a854805475a385739853a971957154715371))).map Grid.toRows)
private def box27679_11_gram68_run64 : Option (Grid 12) := box27679_11_gram68_run64Rows.map Grid.ofRows
private theorem box27679_11_gram68_run64_eq : (box27679_11_gram68_run32.bind (run row27679Orientation.signs 16 0x984098baa8b9a9b8a87598758475a854805475a385739853a971957154715371)) = box27679_11_gram68_run64 := by decide +kernel

private theorem box27679_11_gram68_run : box27679_11_gram67_left.bind (run row27679Orientation.signs 80 0x984098baa8b9a9b8a87598758475a854805475a385739853a9719571547153719740854085a7a375a17575a35471705153415041a387a375a854a35475a3a453a471547185a7a387a175a854a35475a3a47154715341854085a7a387a175a174a35475a3a4535043a4715471a821a32121303210a17575a382737563a132a38721303210a8975341984097402130a39780735471827132719741754173417041) = box27679_11_gram68_run64 :=
  run_from_eq row27679Orientation.signs 32 48 0x984098baa8b9a9b8a87598758475a854805475a385739853a9719571547153719740854085a7a375a17575a35471705153415041a387a375a854a35475a3a453a471547185a7a387a175a854a35475a3a47154715341854085a7a387a175a174a35475a3a4535043a4715471a821a32121303210a17575a382737563a132a38721303210a8975341984097402130a39780735471827132719741754173417041 box27679_11_gram68_run0_eq (run_from_eq row27679Orientation.signs 32 16 0x984098baa8b9a9b8a87598758475a854805475a385739853a9719571547153719740854085a7a375a17575a35471705153415041a387a375a854a35475a3a453a471547185a7a387a175a854a35475a3a47154715341854085a7a387a175a174 box27679_11_gram68_run32_eq (box27679_11_gram68_run64_eq))

def box27679_11_gram68 : Tree 12 := .close 80 0x984098baa8b9a9b8a87598758475a854805475a385739853a9719571547153719740854085a7a375a17575a35471705153415041a387a375a854a35475a3a453a471547185a7a387a175a854a35475a3a47154715341854085a7a387a175a174a35475a3a4535043a4715471a821a32121303210a17575a382737563a132a38721303210a8975341984097402130a39780735471827132719741754173417041
private theorem box27679_11_gram68_checked : box27679_11_gram68.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram67_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram68_run (by decide +kernel)

private def box27679_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram67_right.bind (run row27679Orientation.signs 16 0x5341547175a3a387a0875041a89754719840a397807375639741734170417031))).map Grid.toRows)
private def box27679_11_gram69_run0 : Option (Grid 12) := box27679_11_gram69_run0Rows.map Grid.ofRows
private theorem box27679_11_gram69_run0_eq : (box27679_11_gram67_right.bind (run row27679Orientation.signs 16 0x5341547175a3a387a0875041a89754719840a397807375639741734170417031)) = box27679_11_gram69_run0 := by decide +kernel

private theorem box27679_11_gram69_run : box27679_11_gram67_right.bind (run row27679Orientation.signs 16 0x5341547175a3a387a0875041a89754719840a397807375639741734170417031) = box27679_11_gram69_run0 :=
  box27679_11_gram69_run0_eq

private def box27679_11_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram69_run0 0 0 3 4 (141421893106339) false).map Grid.toRows)
private def box27679_11_gram69_left : Option (Grid 12) := box27679_11_gram69_leftRows.map Grid.ofRows
private theorem box27679_11_gram69_left_eq : splitChild? row27679Orientation.signs box27679_11_gram69_run0 0 0 3 4 (141421893106339) false = box27679_11_gram69_left := by decide +kernel

private def box27679_11_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram69_run0 0 0 3 4 (141421893106339) true).map Grid.toRows)
private def box27679_11_gram69_right : Option (Grid 12) := box27679_11_gram69_rightRows.map Grid.ofRows
private theorem box27679_11_gram69_right_eq : splitChild? row27679Orientation.signs box27679_11_gram69_run0 0 0 3 4 (141421893106339) true = box27679_11_gram69_right := by decide +kernel

private def box27679_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram69_left.bind (run row27679Orientation.signs 32 0x30b9b3a9b0a9a9b8b3a8a975a875a375b08475a385739571a051b49085a753a7a387a187a087a375a175b084a35475a3a871a47184715471a451a397a387a187a895a175a8b4a17475a38193a9739873a45398719571857197415341851085a7a397a387a8b4b08381738073a4539843914390438043754173415431))).map Grid.toRows)
private def box27679_11_gram70_run0 : Option (Grid 12) := box27679_11_gram70_run0Rows.map Grid.ofRows
private theorem box27679_11_gram70_run0_eq : (box27679_11_gram69_left.bind (run row27679Orientation.signs 32 0x30b9b3a9b0a9a9b8b3a8a975a875a375b08475a385739571a051b49085a753a7a387a187a087a375a175b084a35475a3a871a47184715471a451a397a387a187a895a175a8b4a17475a38193a9739873a45398719571857197415341851085a7a397a387a8b4b08381738073a4539843914390438043754173415431)) = box27679_11_gram70_run0 := by decide +kernel

private def box27679_11_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram70_run0.bind (run row27679Orientation.signs 30 0x30b9b3a9b0a9a9b8b3a8a975a875a375b08475a385739571a051b49085a753a7a387a187a087a375a175b084a35475a3a871a47184715471a451a397))).map Grid.toRows)
private def box27679_11_gram70_run32 : Option (Grid 12) := box27679_11_gram70_run32Rows.map Grid.ofRows
private theorem box27679_11_gram70_run32_eq : (box27679_11_gram70_run0.bind (run row27679Orientation.signs 30 0x30b9b3a9b0a9a9b8b3a8a975a875a375b08475a385739571a051b49085a753a7a387a187a087a375a175b084a35475a3a871a47184715471a451a397)) = box27679_11_gram70_run32 := by decide +kernel

private theorem box27679_11_gram70_run : box27679_11_gram69_left.bind (run row27679Orientation.signs 62 0x30b9b3a9b0a9a9b8b3a8a975a875a375b08475a385739571a051b49085a753a7a387a187a087a375a175b084a35475a3a871a47184715471a451a397a387a187a895a175a8b4a17475a38193a9739873a45398719571857197415341851085a7a397a387a8b4b08381738073a4539843914390438043754173415431) = box27679_11_gram70_run32 :=
  run_from_eq row27679Orientation.signs 32 30 0x30b9b3a9b0a9a9b8b3a8a975a875a375b08475a385739571a051b49085a753a7a387a187a087a375a175b084a35475a3a871a47184715471a451a397a387a187a895a175a8b4a17475a38193a9739873a45398719571857197415341851085a7a397a387a8b4b08381738073a4539843914390438043754173415431 box27679_11_gram70_run0_eq (box27679_11_gram70_run32_eq)

def box27679_11_gram70 : Tree 12 := .close 62 0x30b9b3a9b0a9a9b8b3a8a975a875a375b08475a385739571a051b49085a753a7a387a187a087a375a175b084a35475a3a871a47184715471a451a397a387a187a895a175a8b4a17475a38193a9739873a45398719571857197415341851085a7a397a387a8b4b08381738073a4539843914390438043754173415431
private theorem box27679_11_gram70_checked : box27679_11_gram70.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram69_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram70_run (by decide +kernel)

private def box27679_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram69_right.bind (run row27679Orientation.signs 32 0x81748493819398baa8b984a7a8739873a453a971a47154715371a9b0984084a7a375a175b084a05475a3a073a453a871a47154715341a375a175a35475a3a4715471a371b490a387a187a895a395a175b084a35475a35341a9b0b490a49085a7a387a087a895a095957185715471a9b085a7a897a397a095b08475a3a9739871957184719741b490a397a097a387b0848193b0838173a073807398439143904380437341704150314031))).map Grid.toRows)
private def box27679_11_gram71_run0 : Option (Grid 12) := box27679_11_gram71_run0Rows.map Grid.ofRows
private theorem box27679_11_gram71_run0_eq : (box27679_11_gram69_right.bind (run row27679Orientation.signs 32 0x81748493819398baa8b984a7a8739873a453a971a47154715371a9b0984084a7a375a175b084a05475a3a073a453a871a47154715341a375a175a35475a3a4715471a371b490a387a187a895a395a175b084a35475a35341a9b0b490a49085a7a387a087a895a095957185715471a9b085a7a897a397a095b08475a3a9739871957184719741b490a397a097a387b0848193b0838173a073807398439143904380437341704150314031)) = box27679_11_gram71_run0 := by decide +kernel

private def box27679_11_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram71_run0.bind (run row27679Orientation.signs 32 0x81748493819398baa8b984a7a8739873a453a971a47154715371a9b0984084a7a375a175b084a05475a3a073a453a871a47154715341a375a175a35475a3a4715471a371b490a387a187a895a395a175b084a35475a35341a9b0b490a49085a7a387a087a895a0959571))).map Grid.toRows)
private def box27679_11_gram71_run32 : Option (Grid 12) := box27679_11_gram71_run32Rows.map Grid.ofRows
private theorem box27679_11_gram71_run32_eq : (box27679_11_gram71_run0.bind (run row27679Orientation.signs 32 0x81748493819398baa8b984a7a8739873a453a971a47154715371a9b0984084a7a375a175b084a05475a3a073a453a871a47154715341a375a175a35475a3a4715471a371b490a387a187a895a395a175b084a35475a35341a9b0b490a49085a7a387a087a895a0959571)) = box27679_11_gram71_run32 := by decide +kernel

private def box27679_11_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram71_run32.bind (run row27679Orientation.signs 21 0x81748493819398baa8b984a7a8739873a453a971a47154715371a9b0984084a7a375a175b084a05475a3))).map Grid.toRows)
private def box27679_11_gram71_run64 : Option (Grid 12) := box27679_11_gram71_run64Rows.map Grid.ofRows
private theorem box27679_11_gram71_run64_eq : (box27679_11_gram71_run32.bind (run row27679Orientation.signs 21 0x81748493819398baa8b984a7a8739873a453a971a47154715371a9b0984084a7a375a175b084a05475a3)) = box27679_11_gram71_run64 := by decide +kernel

private theorem box27679_11_gram71_run : box27679_11_gram69_right.bind (run row27679Orientation.signs 85 0x81748493819398baa8b984a7a8739873a453a971a47154715371a9b0984084a7a375a175b084a05475a3a073a453a871a47154715341a375a175a35475a3a4715471a371b490a387a187a895a395a175b084a35475a35341a9b0b490a49085a7a387a087a895a095957185715471a9b085a7a897a397a095b08475a3a9739871957184719741b490a397a097a387b0848193b0838173a073807398439143904380437341704150314031) = box27679_11_gram71_run64 :=
  run_from_eq row27679Orientation.signs 32 53 0x81748493819398baa8b984a7a8739873a453a971a47154715371a9b0984084a7a375a175b084a05475a3a073a453a871a47154715341a375a175a35475a3a4715471a371b490a387a187a895a395a175b084a35475a35341a9b0b490a49085a7a387a087a895a095957185715471a9b085a7a897a397a095b08475a3a9739871957184719741b490a397a097a387b0848193b0838173a073807398439143904380437341704150314031 box27679_11_gram71_run0_eq (run_from_eq row27679Orientation.signs 32 21 0x81748493819398baa8b984a7a8739873a453a971a47154715371a9b0984084a7a375a175b084a05475a3a073a453a871a47154715341a375a175a35475a3a4715471a371b490a387a187a895a395a175b084a35475a35341a9b0b490a49085a7a387a087a895a0959571 box27679_11_gram71_run32_eq (box27679_11_gram71_run64_eq))

def box27679_11_gram71 : Tree 12 := .close 85 0x81748493819398baa8b984a7a8739873a453a971a47154715371a9b0984084a7a375a175b084a05475a3a073a453a871a47154715341a375a175a35475a3a4715471a371b490a387a187a895a395a175b084a35475a35341a9b0b490a49085a7a387a087a895a095957185715471a9b085a7a897a397a095b08475a3a9739871957184719741b490a397a097a387b0848193b0838173a073807398439143904380437341704150314031
private theorem box27679_11_gram71_checked : box27679_11_gram71.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram69_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram71_run (by decide +kernel)

def box27679_11_gram69 : Tree 12 := .split 16 0x5341547175a3a387a0875041a89754719840a397807375639741734170417031 3 4 (141421893106339) box27679_11_gram70 box27679_11_gram71
private theorem box27679_11_gram69_checked : box27679_11_gram69.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram67_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram69_run box27679_11_gram69_left_eq box27679_11_gram69_right_eq box27679_11_gram70_checked box27679_11_gram71_checked

def box27679_11_gram67 : Tree 12 := .split 5 0x91439043804373414031 1 7 (-107214441791666) box27679_11_gram68 box27679_11_gram69
private theorem box27679_11_gram67_checked : box27679_11_gram67.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram63_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram67_run box27679_11_gram67_left_eq box27679_11_gram67_right_eq box27679_11_gram68_checked box27679_11_gram69_checked

def box27679_11_gram63 : Tree 12 := .split 0 0x0 3 4 (136561340525120) box27679_11_gram64 box27679_11_gram67
private theorem box27679_11_gram63_checked : box27679_11_gram63.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram57_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram63_run box27679_11_gram63_left_eq box27679_11_gram63_right_eq box27679_11_gram64_checked box27679_11_gram67_checked

def box27679_11_gram57 : Tree 12 := .split 2 0x75415431 1 7 (-116294271945729) box27679_11_gram58 box27679_11_gram63
theorem box27679_11_gram57_checked : box27679_11_gram57.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram56_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram57_run box27679_11_gram57_left_eq box27679_11_gram57_right_eq box27679_11_gram58_checked box27679_11_gram63_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
