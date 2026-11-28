module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram1964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1963_left.bind (run row27686Orientation.signs 15 0x61a5a2732173a65363523210527321733210217353713210217375a1a371))).map Grid.toRows)
private def box27686_25_gram1964_run0 : Option (Grid 12) := box27686_25_gram1964_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1964_run0_eq : (box27686_25_gram1963_left.bind (run row27686Orientation.signs 15 0x61a5a2732173a65363523210527321733210217353713210217375a1a371)) = box27686_25_gram1964_run0 := by decide +kernel

private theorem box27686_25_gram1964_run : box27686_25_gram1963_left.bind (run row27686Orientation.signs 15 0x61a5a2732173a65363523210527321733210217353713210217375a1a371) = box27686_25_gram1964_run0 :=
  box27686_25_gram1964_run0_eq

private def box27686_25_gram1964_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1964_run0 0 0 1 10 (128847213238437) false).map Grid.toRows)
private def box27686_25_gram1964_left : Option (Grid 12) := box27686_25_gram1964_leftRows.map Grid.ofRows
private theorem box27686_25_gram1964_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1964_run0 0 0 1 10 (128847213238437) false = box27686_25_gram1964_left := by decide +kernel

private def box27686_25_gram1964_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1964_run0 0 0 1 10 (128847213238437) true).map Grid.toRows)
private def box27686_25_gram1964_right : Option (Grid 12) := box27686_25_gram1964_rightRows.map Grid.ofRows
private theorem box27686_25_gram1964_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1964_run0 0 0 1 10 (128847213238437) true = box27686_25_gram1964_right := by decide +kernel

private def box27686_25_gram1965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1964_left.bind (run row27686Orientation.signs 24 0x617587a1762132106175817387a17621817321734031321043a761a587a321737653635287a175a1a471a371a6213210))).map Grid.toRows)
private def box27686_25_gram1965_run0 : Option (Grid 12) := box27686_25_gram1965_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1965_run0_eq : (box27686_25_gram1964_left.bind (run row27686Orientation.signs 24 0x617587a1762132106175817387a17621817321734031321043a761a587a321737653635287a175a1a471a371a6213210)) = box27686_25_gram1965_run0 := by decide +kernel

private theorem box27686_25_gram1965_run : box27686_25_gram1964_left.bind (run row27686Orientation.signs 24 0x617587a1762132106175817387a17621817321734031321043a761a587a321737653635287a175a1a471a371a6213210) = box27686_25_gram1965_run0 :=
  box27686_25_gram1965_run0_eq

private def box27686_25_gram1965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1965_run0 0 0 3 7 (49200994107061) false).map Grid.toRows)
private def box27686_25_gram1965_left : Option (Grid 12) := box27686_25_gram1965_leftRows.map Grid.ofRows
private theorem box27686_25_gram1965_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1965_run0 0 0 3 7 (49200994107061) false = box27686_25_gram1965_left := by decide +kernel

private def box27686_25_gram1965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1965_run0 0 0 3 7 (49200994107061) true).map Grid.toRows)
private def box27686_25_gram1965_right : Option (Grid 12) := box27686_25_gram1965_rightRows.map Grid.ofRows
private theorem box27686_25_gram1965_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1965_run0 0 0 3 7 (49200994107061) true = box27686_25_gram1965_right := by decide +kernel

private def box27686_25_gram1966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1965_left.bind (run row27686Orientation.signs 32 0x8162826186b996b898b661a582738173217387a196719731a6218621762198409140321096b884a798b66175a27382738173217380739143904387a182a1967197314031862176219840321084a743a787a382a3a273827381732173807391439043a37143717031))).map Grid.toRows)
private def box27686_25_gram1966_run0 : Option (Grid 12) := box27686_25_gram1966_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1966_run0_eq : (box27686_25_gram1965_left.bind (run row27686Orientation.signs 32 0x8162826186b996b898b661a582738173217387a196719731a6218621762198409140321096b884a798b66175a27382738173217380739143904387a182a1967197314031862176219840321084a743a787a382a3a273827381732173807391439043a37143717031)) = box27686_25_gram1966_run0 := by decide +kernel

private def box27686_25_gram1966_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1966_run0.bind (run row27686Orientation.signs 20 0x8162826186b996b898b661a582738173217387a196719731a6218621762198409140321096b884a7))).map Grid.toRows)
private def box27686_25_gram1966_run32 : Option (Grid 12) := box27686_25_gram1966_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1966_run32_eq : (box27686_25_gram1966_run0.bind (run row27686Orientation.signs 20 0x8162826186b996b898b661a582738173217387a196719731a6218621762198409140321096b884a7)) = box27686_25_gram1966_run32 := by decide +kernel

private theorem box27686_25_gram1966_run : box27686_25_gram1965_left.bind (run row27686Orientation.signs 52 0x8162826186b996b898b661a582738173217387a196719731a6218621762198409140321096b884a798b66175a27382738173217380739143904387a182a1967197314031862176219840321084a743a787a382a3a273827381732173807391439043a37143717031) = box27686_25_gram1966_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x8162826186b996b898b661a582738173217387a196719731a6218621762198409140321096b884a798b66175a27382738173217380739143904387a182a1967197314031862176219840321084a743a787a382a3a273827381732173807391439043a37143717031 box27686_25_gram1966_run0_eq (box27686_25_gram1966_run32_eq)

def box27686_25_gram1966 : Tree 12 := .close 52 0x8162826186b996b898b661a582738173217387a196719731a6218621762198409140321096b884a798b66175a27382738173217380739143904387a182a1967197314031862176219840321084a743a787a382a3a273827381732173807391439043a37143717031
private theorem box27686_25_gram1966_checked : box27686_25_gram1966.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1965_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1966_run (by decide +kernel)

private def box27686_25_gram1967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1965_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6617582738173217387a196719731862176219840321084a7617582738173217380739143904387a140317621321043a787a381732173a37143717031))).map Grid.toRows)
private def box27686_25_gram1967_run0 : Option (Grid 12) := box27686_25_gram1967_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1967_run0_eq : (box27686_25_gram1965_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6617582738173217387a196719731862176219840321084a7617582738173217380739143904387a140317621321043a787a381732173a37143717031)) = box27686_25_gram1967_run0 := by decide +kernel

private def box27686_25_gram1967_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1967_run0.bind (run row27686Orientation.signs 2 0x826186b9))).map Grid.toRows)
private def box27686_25_gram1967_run32 : Option (Grid 12) := box27686_25_gram1967_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1967_run32_eq : (box27686_25_gram1967_run0.bind (run row27686Orientation.signs 2 0x826186b9)) = box27686_25_gram1967_run32 := by decide +kernel

private theorem box27686_25_gram1967_run : box27686_25_gram1965_right.bind (run row27686Orientation.signs 34 0x826186b996b898b6617582738173217387a196719731862176219840321084a7617582738173217380739143904387a140317621321043a787a381732173a37143717031) = box27686_25_gram1967_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x826186b996b898b6617582738173217387a196719731862176219840321084a7617582738173217380739143904387a140317621321043a787a381732173a37143717031 box27686_25_gram1967_run0_eq (box27686_25_gram1967_run32_eq)

def box27686_25_gram1967 : Tree 12 := .close 34 0x826186b996b898b6617582738173217387a196719731862176219840321084a7617582738173217380739143904387a140317621321043a787a381732173a37143717031
private theorem box27686_25_gram1967_checked : box27686_25_gram1967.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1965_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1967_run (by decide +kernel)

def box27686_25_gram1965 : Tree 12 := .split 24 0x617587a1762132106175817387a17621817321734031321043a761a587a321737653635287a175a1a471a371a6213210 3 7 (49200994107061) box27686_25_gram1966 box27686_25_gram1967
private theorem box27686_25_gram1965_checked : box27686_25_gram1965.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1964_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1965_run box27686_25_gram1965_left_eq box27686_25_gram1965_right_eq box27686_25_gram1966_checked box27686_25_gram1967_checked

private def box27686_25_gram1968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1964_right.bind (run row27686Orientation.signs 1 0x7653))).map Grid.toRows)
private def box27686_25_gram1968_run0 : Option (Grid 12) := box27686_25_gram1968_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1968_run0_eq : (box27686_25_gram1964_right.bind (run row27686Orientation.signs 1 0x7653)) = box27686_25_gram1968_run0 := by decide +kernel

private theorem box27686_25_gram1968_run : box27686_25_gram1964_right.bind (run row27686Orientation.signs 1 0x7653) = box27686_25_gram1968_run0 :=
  box27686_25_gram1968_run0_eq

private def box27686_25_gram1968_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1968_run0 0 0 3 7 (49200994107061) false).map Grid.toRows)
private def box27686_25_gram1968_left : Option (Grid 12) := box27686_25_gram1968_leftRows.map Grid.ofRows
private theorem box27686_25_gram1968_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1968_run0 0 0 3 7 (49200994107061) false = box27686_25_gram1968_left := by decide +kernel

private def box27686_25_gram1968_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1968_run0 0 0 3 7 (49200994107061) true).map Grid.toRows)
private def box27686_25_gram1968_right : Option (Grid 12) := box27686_25_gram1968_rightRows.map Grid.ofRows
private theorem box27686_25_gram1968_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1968_run0 0 0 3 7 (49200994107061) true = box27686_25_gram1968_right := by decide +kernel

private def box27686_25_gram1969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1968_left.bind (run row27686Orientation.signs 15 0x87a161a52173a621321021733210a27321734031321043a787a32173a371))).map Grid.toRows)
private def box27686_25_gram1969_run0 : Option (Grid 12) := box27686_25_gram1969_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1969_run0_eq : (box27686_25_gram1968_left.bind (run row27686Orientation.signs 15 0x87a161a52173a621321021733210a27321734031321043a787a32173a371)) = box27686_25_gram1969_run0 := by decide +kernel

private theorem box27686_25_gram1969_run : box27686_25_gram1968_left.bind (run row27686Orientation.signs 15 0x87a161a52173a621321021733210a27321734031321043a787a32173a371) = box27686_25_gram1969_run0 :=
  box27686_25_gram1969_run0_eq

private def box27686_25_gram1969_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1969_run0 0 0 1 7 (-44146443623975) false).map Grid.toRows)
private def box27686_25_gram1969_left : Option (Grid 12) := box27686_25_gram1969_leftRows.map Grid.ofRows
private theorem box27686_25_gram1969_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1969_run0 0 0 1 7 (-44146443623975) false = box27686_25_gram1969_left := by decide +kernel

private def box27686_25_gram1969_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1969_run0 0 0 1 7 (-44146443623975) true).map Grid.toRows)
private def box27686_25_gram1969_right : Option (Grid 12) := box27686_25_gram1969_rightRows.map Grid.ofRows
private theorem box27686_25_gram1969_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1969_run0 0 0 1 7 (-44146443623975) true = box27686_25_gram1969_right := by decide +kernel

private def box27686_25_gram1970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1969_left.bind (run row27686Orientation.signs 22 0x96b898b69671867197317621984084a7617587a380a32173a07380739143904375a1a471a371437170317621))).map Grid.toRows)
private def box27686_25_gram1970_run0 : Option (Grid 12) := box27686_25_gram1970_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1970_run0_eq : (box27686_25_gram1969_left.bind (run row27686Orientation.signs 22 0x96b898b69671867197317621984084a7617587a380a32173a07380739143904375a1a471a371437170317621)) = box27686_25_gram1970_run0 := by decide +kernel

private theorem box27686_25_gram1970_run : box27686_25_gram1969_left.bind (run row27686Orientation.signs 22 0x96b898b69671867197317621984084a7617587a380a32173a07380739143904375a1a471a371437170317621) = box27686_25_gram1970_run0 :=
  box27686_25_gram1970_run0_eq

def box27686_25_gram1970 : Tree 12 := .close 22 0x96b898b69671867197317621984084a7617587a380a32173a07380739143904375a1a471a371437170317621
private theorem box27686_25_gram1970_checked : box27686_25_gram1970.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1969_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1970_run (by decide +kernel)

private def box27686_25_gram1971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1969_right.bind (run row27686Orientation.signs 21 0x63b996b8b39898b6987196718671637197317621617587a381732173914387a175a1a371437176213210))).map Grid.toRows)
private def box27686_25_gram1971_run0 : Option (Grid 12) := box27686_25_gram1971_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1971_run0_eq : (box27686_25_gram1969_right.bind (run row27686Orientation.signs 21 0x63b996b8b39898b6987196718671637197317621617587a381732173914387a175a1a371437176213210)) = box27686_25_gram1971_run0 := by decide +kernel

private theorem box27686_25_gram1971_run : box27686_25_gram1969_right.bind (run row27686Orientation.signs 21 0x63b996b8b39898b6987196718671637197317621617587a381732173914387a175a1a371437176213210) = box27686_25_gram1971_run0 :=
  box27686_25_gram1971_run0_eq

def box27686_25_gram1971 : Tree 12 := .close 21 0x63b996b8b39898b6987196718671637197317621617587a381732173914387a175a1a371437176213210
private theorem box27686_25_gram1971_checked : box27686_25_gram1971.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1969_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1971_run (by decide +kernel)

def box27686_25_gram1969 : Tree 12 := .split 15 0x87a161a52173a621321021733210a27321734031321043a787a32173a371 1 7 (-44146443623975) box27686_25_gram1970 box27686_25_gram1971
private theorem box27686_25_gram1969_checked : box27686_25_gram1969.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1968_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1969_run box27686_25_gram1969_left_eq box27686_25_gram1969_right_eq box27686_25_gram1970_checked box27686_25_gram1971_checked

private def box27686_25_gram1972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1968_right.bind (run row27686Orientation.signs 16 0x6175217387a176213210617521737621321021734031321043a787a32173a371))).map Grid.toRows)
private def box27686_25_gram1972_run0 : Option (Grid 12) := box27686_25_gram1972_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1972_run0_eq : (box27686_25_gram1968_right.bind (run row27686Orientation.signs 16 0x6175217387a176213210617521737621321021734031321043a787a32173a371)) = box27686_25_gram1972_run0 := by decide +kernel

private theorem box27686_25_gram1972_run : box27686_25_gram1968_right.bind (run row27686Orientation.signs 16 0x6175217387a176213210617521737621321021734031321043a787a32173a371) = box27686_25_gram1972_run0 :=
  box27686_25_gram1972_run0_eq

private def box27686_25_gram1972_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1972_run0 0 0 1 7 (-44146443623975) false).map Grid.toRows)
private def box27686_25_gram1972_left : Option (Grid 12) := box27686_25_gram1972_leftRows.map Grid.ofRows
private theorem box27686_25_gram1972_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1972_run0 0 0 1 7 (-44146443623975) false = box27686_25_gram1972_left := by decide +kernel

private def box27686_25_gram1972_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1972_run0 0 0 1 7 (-44146443623975) true).map Grid.toRows)
private def box27686_25_gram1972_right : Option (Grid 12) := box27686_25_gram1972_rightRows.map Grid.ofRows
private theorem box27686_25_gram1972_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1972_run0 0 0 1 7 (-44146443623975) true = box27686_25_gram1972_right := by decide +kernel

private def box27686_25_gram1973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1972_left.bind (run row27686Orientation.signs 32 0x63b8b39898b66375987396715371973186217621984084a7617587a382a380a3a273827381732173a07380739143904375a182a1a471a3714371703176213210))).map Grid.toRows)
private def box27686_25_gram1973_run0 : Option (Grid 12) := box27686_25_gram1973_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1973_run0_eq : (box27686_25_gram1972_left.bind (run row27686Orientation.signs 32 0x63b8b39898b66375987396715371973186217621984084a7617587a382a380a3a273827381732173a07380739143904375a182a1a471a3714371703176213210)) = box27686_25_gram1973_run0 := by decide +kernel

private theorem box27686_25_gram1973_run : box27686_25_gram1972_left.bind (run row27686Orientation.signs 32 0x63b8b39898b66375987396715371973186217621984084a7617587a382a380a3a273827381732173a07380739143904375a182a1a471a3714371703176213210) = box27686_25_gram1973_run0 :=
  box27686_25_gram1973_run0_eq

def box27686_25_gram1973 : Tree 12 := .close 32 0x63b8b39898b66375987396715371973186217621984084a7617587a382a380a3a273827381732173a07380739143904375a182a1a471a3714371703176213210
private theorem box27686_25_gram1973_checked : box27686_25_gram1973.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1972_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1973_run (by decide +kernel)

private def box27686_25_gram1974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1972_right.bind (run row27686Orientation.signs 22 0x63b996b8b39898b6987196716371973186217621617587a382a3a273827381732173914387a175a1a3714371))).map Grid.toRows)
private def box27686_25_gram1974_run0 : Option (Grid 12) := box27686_25_gram1974_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1974_run0_eq : (box27686_25_gram1972_right.bind (run row27686Orientation.signs 22 0x63b996b8b39898b6987196716371973186217621617587a382a3a273827381732173914387a175a1a3714371)) = box27686_25_gram1974_run0 := by decide +kernel

private theorem box27686_25_gram1974_run : box27686_25_gram1972_right.bind (run row27686Orientation.signs 22 0x63b996b8b39898b6987196716371973186217621617587a382a3a273827381732173914387a175a1a3714371) = box27686_25_gram1974_run0 :=
  box27686_25_gram1974_run0_eq

def box27686_25_gram1974 : Tree 12 := .close 22 0x63b996b8b39898b6987196716371973186217621617587a382a3a273827381732173914387a175a1a3714371
private theorem box27686_25_gram1974_checked : box27686_25_gram1974.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1972_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1974_run (by decide +kernel)

def box27686_25_gram1972 : Tree 12 := .split 16 0x6175217387a176213210617521737621321021734031321043a787a32173a371 1 7 (-44146443623975) box27686_25_gram1973 box27686_25_gram1974
private theorem box27686_25_gram1972_checked : box27686_25_gram1972.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1968_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1972_run box27686_25_gram1972_left_eq box27686_25_gram1972_right_eq box27686_25_gram1973_checked box27686_25_gram1974_checked

def box27686_25_gram1968 : Tree 12 := .split 1 0x7653 3 7 (49200994107061) box27686_25_gram1969 box27686_25_gram1972
private theorem box27686_25_gram1968_checked : box27686_25_gram1968.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1964_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1968_run box27686_25_gram1968_left_eq box27686_25_gram1968_right_eq box27686_25_gram1969_checked box27686_25_gram1972_checked

def box27686_25_gram1964 : Tree 12 := .split 15 0x61a5a2732173a65363523210527321733210217353713210217375a1a371 1 10 (128847213238437) box27686_25_gram1965 box27686_25_gram1968
theorem box27686_25_gram1964_checked : box27686_25_gram1964.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1963_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1964_run box27686_25_gram1964_left_eq box27686_25_gram1964_right_eq box27686_25_gram1965_checked box27686_25_gram1968_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
