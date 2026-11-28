module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram386_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_27_gram387_run0 : Option (Grid 12) := box27686_27_gram387_run0Rows.map Grid.ofRows
private theorem box27686_27_gram387_run0_eq : (box27686_27_gram386_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_27_gram387_run0 := by decide +kernel

private theorem box27686_27_gram387_run : box27686_27_gram386_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_27_gram387_run0 :=
  box27686_27_gram387_run0_eq

private def box27686_27_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram387_run0 0 0 1 10 (96003797649717) false).map Grid.toRows)
private def box27686_27_gram387_left : Option (Grid 12) := box27686_27_gram387_leftRows.map Grid.ofRows
private theorem box27686_27_gram387_left_eq : splitChild? row27686Orientation.signs box27686_27_gram387_run0 0 0 1 10 (96003797649717) false = box27686_27_gram387_left := by decide +kernel

private def box27686_27_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram387_run0 0 0 1 10 (96003797649717) true).map Grid.toRows)
private def box27686_27_gram387_right : Option (Grid 12) := box27686_27_gram387_rightRows.map Grid.ofRows
private theorem box27686_27_gram387_right_eq : splitChild? row27686Orientation.signs box27686_27_gram387_run0 0 0 1 10 (96003797649717) true = box27686_27_gram387_right := by decide +kernel

private def box27686_27_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram387_left.bind (run row27686Orientation.signs 26 0x8174849387a14391917481748493978387a1981091749783817387a198108173807387a187a3a34191434371437575a154a1a471))).map Grid.toRows)
private def box27686_27_gram388_run0 : Option (Grid 12) := box27686_27_gram388_run0Rows.map Grid.ofRows
private theorem box27686_27_gram388_run0_eq : (box27686_27_gram387_left.bind (run row27686Orientation.signs 26 0x8174849387a14391917481748493978387a1981091749783817387a198108173807387a187a3a34191434371437575a154a1a471)) = box27686_27_gram388_run0 := by decide +kernel

private theorem box27686_27_gram388_run : box27686_27_gram387_left.bind (run row27686Orientation.signs 26 0x8174849387a14391917481748493978387a1981091749783817387a198108173807387a187a3a34191434371437575a154a1a471) = box27686_27_gram388_run0 :=
  box27686_27_gram388_run0_eq

def box27686_27_gram388 : Tree 12 := .close 26 0x8174849387a14391917481748493978387a1981091749783817387a198108173807387a187a3a34191434371437575a154a1a471
private theorem box27686_27_gram388_checked : box27686_27_gram388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram387_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram388_run (by decide +kernel)

private def box27686_27_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram387_right.bind (run row27686Orientation.signs 7 0x403191434371437575a154a1a471))).map Grid.toRows)
private def box27686_27_gram389_run0 : Option (Grid 12) := box27686_27_gram389_run0Rows.map Grid.ofRows
private theorem box27686_27_gram389_run0_eq : (box27686_27_gram387_right.bind (run row27686Orientation.signs 7 0x403191434371437575a154a1a471)) = box27686_27_gram389_run0 := by decide +kernel

private theorem box27686_27_gram389_run : box27686_27_gram387_right.bind (run row27686Orientation.signs 7 0x403191434371437575a154a1a471) = box27686_27_gram389_run0 :=
  box27686_27_gram389_run0_eq

private def box27686_27_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram389_run0 0 0 3 7 (-14799633971490) false).map Grid.toRows)
private def box27686_27_gram389_left : Option (Grid 12) := box27686_27_gram389_leftRows.map Grid.ofRows
private theorem box27686_27_gram389_left_eq : splitChild? row27686Orientation.signs box27686_27_gram389_run0 0 0 3 7 (-14799633971490) false = box27686_27_gram389_left := by decide +kernel

private def box27686_27_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram389_run0 0 0 3 7 (-14799633971490) true).map Grid.toRows)
private def box27686_27_gram389_right : Option (Grid 12) := box27686_27_gram389_rightRows.map Grid.ofRows
private theorem box27686_27_gram389_right_eq : splitChild? row27686Orientation.signs box27686_27_gram389_run0 0 0 3 7 (-14799633971490) true = box27686_27_gram389_right := by decide +kernel

private def box27686_27_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram389_left.bind (run row27686Orientation.signs 3 0x914091434371))).map Grid.toRows)
private def box27686_27_gram390_run0 : Option (Grid 12) := box27686_27_gram390_run0Rows.map Grid.ofRows
private theorem box27686_27_gram390_run0_eq : (box27686_27_gram389_left.bind (run row27686Orientation.signs 3 0x914091434371)) = box27686_27_gram390_run0 := by decide +kernel

private theorem box27686_27_gram390_run : box27686_27_gram389_left.bind (run row27686Orientation.signs 3 0x914091434371) = box27686_27_gram390_run0 :=
  box27686_27_gram390_run0_eq

private def box27686_27_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram390_run0 0 0 1 7 (-107299416468304) false).map Grid.toRows)
private def box27686_27_gram390_left : Option (Grid 12) := box27686_27_gram390_leftRows.map Grid.ofRows
private theorem box27686_27_gram390_left_eq : splitChild? row27686Orientation.signs box27686_27_gram390_run0 0 0 1 7 (-107299416468304) false = box27686_27_gram390_left := by decide +kernel

private def box27686_27_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram390_run0 0 0 1 7 (-107299416468304) true).map Grid.toRows)
private def box27686_27_gram390_right : Option (Grid 12) := box27686_27_gram390_rightRows.map Grid.ofRows
private theorem box27686_27_gram390_right_eq : splitChild? row27686Orientation.signs box27686_27_gram390_run0 0 0 1 7 (-107299416468304) true = box27686_27_gram390_right := by decide +kernel

private def box27686_27_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram390_left.bind (run row27686Orientation.signs 8 0x73a887939871974087a3a37197417031))).map Grid.toRows)
private def box27686_27_gram391_run0 : Option (Grid 12) := box27686_27_gram391_run0Rows.map Grid.ofRows
private theorem box27686_27_gram391_run0_eq : (box27686_27_gram390_left.bind (run row27686Orientation.signs 8 0x73a887939871974087a3a37197417031)) = box27686_27_gram391_run0 := by decide +kernel

private theorem box27686_27_gram391_run : box27686_27_gram390_left.bind (run row27686Orientation.signs 8 0x73a887939871974087a3a37197417031) = box27686_27_gram391_run0 :=
  box27686_27_gram391_run0_eq

def box27686_27_gram391 : Tree 12 := .close 8 0x73a887939871974087a3a37197417031
private theorem box27686_27_gram391_checked : box27686_27_gram391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram390_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram391_run (by decide +kernel)

private def box27686_27_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram390_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b753b7813270b398b198b794917497839873b5739173817387a1b7819783817387a18741b7a8817387a184a1874181738471b39887938493b1939873917381739871974087a375a1a471a3715371437197417031))).map Grid.toRows)
private def box27686_27_gram392_run0 : Option (Grid 12) := box27686_27_gram392_run0Rows.map Grid.ofRows
private theorem box27686_27_gram392_run0_eq : (box27686_27_gram390_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b753b7813270b398b198b794917497839873b5739173817387a1b7819783817387a18741b7a8817387a184a1874181738471b39887938493b1939873917381739871974087a375a1a471a3715371437197417031)) = box27686_27_gram392_run0 := by decide +kernel

private def box27686_27_gram392_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram392_run0.bind (run row27686Orientation.signs 15 0x52b6b265b573b2735273b753b7813270b398b198b794917497839873b573))).map Grid.toRows)
private def box27686_27_gram392_run32 : Option (Grid 12) := box27686_27_gram392_run32Rows.map Grid.ofRows
private theorem box27686_27_gram392_run32_eq : (box27686_27_gram392_run0.bind (run row27686Orientation.signs 15 0x52b6b265b573b2735273b753b7813270b398b198b794917497839873b573)) = box27686_27_gram392_run32 := by decide +kernel

private theorem box27686_27_gram392_run : box27686_27_gram390_right.bind (run row27686Orientation.signs 47 0x52b6b265b573b2735273b753b7813270b398b198b794917497839873b5739173817387a1b7819783817387a18741b7a8817387a184a1874181738471b39887938493b1939873917381739871974087a375a1a471a3715371437197417031) = box27686_27_gram392_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x52b6b265b573b2735273b753b7813270b398b198b794917497839873b5739173817387a1b7819783817387a18741b7a8817387a184a1874181738471b39887938493b1939873917381739871974087a375a1a471a3715371437197417031 box27686_27_gram392_run0_eq (box27686_27_gram392_run32_eq)

def box27686_27_gram392 : Tree 12 := .close 47 0x52b6b265b573b2735273b753b7813270b398b198b794917497839873b5739173817387a1b7819783817387a18741b7a8817387a184a1874181738471b39887938493b1939873917381739871974087a375a1a471a3715371437197417031
private theorem box27686_27_gram392_checked : box27686_27_gram392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram390_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram392_run (by decide +kernel)

def box27686_27_gram390 : Tree 12 := .split 3 0x914091434371 1 7 (-107299416468304) box27686_27_gram391 box27686_27_gram392
private theorem box27686_27_gram390_checked : box27686_27_gram390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram389_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram390_run box27686_27_gram390_left_eq box27686_27_gram390_right_eq box27686_27_gram391_checked box27686_27_gram392_checked

private theorem box27686_27_gram393_run : box27686_27_gram389_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram389_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram389_right

private def box27686_27_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram389_right 0 0 1 7 (-107299416468304) false).map Grid.toRows)
private def box27686_27_gram393_left : Option (Grid 12) := box27686_27_gram393_leftRows.map Grid.ofRows
private theorem box27686_27_gram393_left_eq : splitChild? row27686Orientation.signs box27686_27_gram389_right 0 0 1 7 (-107299416468304) false = box27686_27_gram393_left := by decide +kernel

private def box27686_27_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram389_right 0 0 1 7 (-107299416468304) true).map Grid.toRows)
private def box27686_27_gram393_right : Option (Grid 12) := box27686_27_gram393_rightRows.map Grid.ofRows
private theorem box27686_27_gram393_right_eq : splitChild? row27686Orientation.signs box27686_27_gram389_right 0 0 1 7 (-107299416468304) true = box27686_27_gram393_right := by decide +kernel

private def box27686_27_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram393_left.bind (run row27686Orientation.signs 24 0x87a387939731a37073a8a387a09491748793a9839783987390739871a0414031974087a3a073a471a371437197417031))).map Grid.toRows)
private def box27686_27_gram394_run0 : Option (Grid 12) := box27686_27_gram394_run0Rows.map Grid.ofRows
private theorem box27686_27_gram394_run0_eq : (box27686_27_gram393_left.bind (run row27686Orientation.signs 24 0x87a387939731a37073a8a387a09491748793a9839783987390739871a0414031974087a3a073a471a371437197417031)) = box27686_27_gram394_run0 := by decide +kernel

private theorem box27686_27_gram394_run : box27686_27_gram393_left.bind (run row27686Orientation.signs 24 0x87a387939731a37073a8a387a09491748793a9839783987390739871a0414031974087a3a073a471a371437197417031) = box27686_27_gram394_run0 :=
  box27686_27_gram394_run0_eq

def box27686_27_gram394 : Tree 12 := .close 24 0x87a387939731a37073a8a387a09491748793a9839783987390739871a0414031974087a3a073a471a371437197417031
private theorem box27686_27_gram394_checked : box27686_27_gram394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram393_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram394_run (by decide +kernel)

private def box27686_27_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram393_right.bind (run row27686Orientation.signs 30 0x93a8a3878793a983987387a1a9719731917497839173817387a19783817387a187418173879384939740981080739731403187a39143a37143717031))).map Grid.toRows)
private def box27686_27_gram395_run0 : Option (Grid 12) := box27686_27_gram395_run0Rows.map Grid.ofRows
private theorem box27686_27_gram395_run0_eq : (box27686_27_gram393_right.bind (run row27686Orientation.signs 30 0x93a8a3878793a983987387a1a9719731917497839173817387a19783817387a187418173879384939740981080739731403187a39143a37143717031)) = box27686_27_gram395_run0 := by decide +kernel

private theorem box27686_27_gram395_run : box27686_27_gram393_right.bind (run row27686Orientation.signs 30 0x93a8a3878793a983987387a1a9719731917497839173817387a19783817387a187418173879384939740981080739731403187a39143a37143717031) = box27686_27_gram395_run0 :=
  box27686_27_gram395_run0_eq

def box27686_27_gram395 : Tree 12 := .close 30 0x93a8a3878793a983987387a1a9719731917497839173817387a19783817387a187418173879384939740981080739731403187a39143a37143717031
private theorem box27686_27_gram395_checked : box27686_27_gram395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram393_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram395_run (by decide +kernel)

def box27686_27_gram393 : Tree 12 := .split 0 0x0 1 7 (-107299416468304) box27686_27_gram394 box27686_27_gram395
private theorem box27686_27_gram393_checked : box27686_27_gram393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram389_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram393_run box27686_27_gram393_left_eq box27686_27_gram393_right_eq box27686_27_gram394_checked box27686_27_gram395_checked

def box27686_27_gram389 : Tree 12 := .split 7 0x403191434371437575a154a1a471 3 7 (-14799633971490) box27686_27_gram390 box27686_27_gram393
private theorem box27686_27_gram389_checked : box27686_27_gram389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram387_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram389_run box27686_27_gram389_left_eq box27686_27_gram389_right_eq box27686_27_gram390_checked box27686_27_gram393_checked

def box27686_27_gram387 : Tree 12 := .split 1 0x7031 1 10 (96003797649717) box27686_27_gram388 box27686_27_gram389
theorem box27686_27_gram387_checked : box27686_27_gram387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram386_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram387_run box27686_27_gram387_left_eq box27686_27_gram387_right_eq box27686_27_gram388_checked box27686_27_gram389_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
