module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram159_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_11_gram243_run0 : Option (Grid 11) := box17503_11_gram243_run0Rows.map Grid.ofRows
private theorem box17503_11_gram243_run0_eq : (box17503_11_gram159_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_11_gram243_run0 := by decide +kernel

private theorem box17503_11_gram243_run : box17503_11_gram159_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_11_gram243_run0 :=
  box17503_11_gram243_run0_eq

private def box17503_11_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram243_run0 0 0 1 10 (74612961007904) false).map Grid.toRows)
private def box17503_11_gram243_left : Option (Grid 11) := box17503_11_gram243_leftRows.map Grid.ofRows
private theorem box17503_11_gram243_left_eq : splitChild? row17503Orientation.signs box17503_11_gram243_run0 0 0 1 10 (74612961007904) false = box17503_11_gram243_left := by decide +kernel

private def box17503_11_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram243_run0 0 0 1 10 (74612961007904) true).map Grid.toRows)
private def box17503_11_gram243_right : Option (Grid 11) := box17503_11_gram243_rightRows.map Grid.ofRows
private theorem box17503_11_gram243_right_eq : splitChild? row17503Orientation.signs box17503_11_gram243_run0 0 0 1 10 (74612961007904) true = box17503_11_gram243_right := by decide +kernel

private theorem box17503_11_gram244_run : box17503_11_gram243_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram243_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram243_left

private def box17503_11_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram243_left 0 0 8 10 (-174423483979418) false).map Grid.toRows)
private def box17503_11_gram244_left : Option (Grid 11) := box17503_11_gram244_leftRows.map Grid.ofRows
private theorem box17503_11_gram244_left_eq : splitChild? row17503Orientation.signs box17503_11_gram243_left 0 0 8 10 (-174423483979418) false = box17503_11_gram244_left := by decide +kernel

private def box17503_11_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram243_left 0 0 8 10 (-174423483979418) true).map Grid.toRows)
private def box17503_11_gram244_right : Option (Grid 11) := box17503_11_gram244_rightRows.map Grid.ofRows
private theorem box17503_11_gram244_right_eq : splitChild? row17503Orientation.signs box17503_11_gram243_left 0 0 8 10 (-174423483979418) true = box17503_11_gram244_right := by decide +kernel

private def box17503_11_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram244_left.bind (run row17503Orientation.signs 3 0xa941903191a8))).map Grid.toRows)
private def box17503_11_gram245_run0 : Option (Grid 11) := box17503_11_gram245_run0Rows.map Grid.ofRows
private theorem box17503_11_gram245_run0_eq : (box17503_11_gram244_left.bind (run row17503Orientation.signs 3 0xa941903191a8)) = box17503_11_gram245_run0 := by decide +kernel

private theorem box17503_11_gram245_run : box17503_11_gram244_left.bind (run row17503Orientation.signs 3 0xa941903191a8) = box17503_11_gram245_run0 :=
  box17503_11_gram245_run0_eq

private def box17503_11_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram245_run0 0 0 1 8 (175158244879040) false).map Grid.toRows)
private def box17503_11_gram245_left : Option (Grid 11) := box17503_11_gram245_leftRows.map Grid.ofRows
private theorem box17503_11_gram245_left_eq : splitChild? row17503Orientation.signs box17503_11_gram245_run0 0 0 1 8 (175158244879040) false = box17503_11_gram245_left := by decide +kernel

private def box17503_11_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram245_run0 0 0 1 8 (175158244879040) true).map Grid.toRows)
private def box17503_11_gram245_right : Option (Grid 11) := box17503_11_gram245_rightRows.map Grid.ofRows
private theorem box17503_11_gram245_right_eq : splitChild? row17503Orientation.signs box17503_11_gram245_run0 0 0 1 8 (175158244879040) true = box17503_11_gram245_right := by decide +kernel

private def box17503_11_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram245_left.bind (run row17503Orientation.signs 8 0x729692a1a980321021a090a1a041403197a14381718387a184a1a0818031))).map Grid.toRows)
private def box17503_11_gram246_run0 : Option (Grid 11) := box17503_11_gram246_run0Rows.map Grid.ofRows
private theorem box17503_11_gram246_run0_eq : (box17503_11_gram245_left.bind (run row17503Orientation.signs 8 0x729692a1a980321021a090a1a041403197a14381718387a184a1a0818031)) = box17503_11_gram246_run0 := by decide +kernel

private def box17503_11_gram246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram246_run0.bind (run row17503Orientation.signs 7 0x729692a1a980321021a090a1a041))).map Grid.toRows)
private def box17503_11_gram246_run8 : Option (Grid 11) := box17503_11_gram246_run8Rows.map Grid.ofRows
private theorem box17503_11_gram246_run8_eq : (box17503_11_gram246_run0.bind (run row17503Orientation.signs 7 0x729692a1a980321021a090a1a041)) = box17503_11_gram246_run8 := by decide +kernel

private theorem box17503_11_gram246_run : box17503_11_gram245_left.bind (run row17503Orientation.signs 15 0x729692a1a980321021a090a1a041403197a14381718387a184a1a0818031) = box17503_11_gram246_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x729692a1a980321021a090a1a041403197a14381718387a184a1a0818031 box17503_11_gram246_run0_eq (box17503_11_gram246_run8_eq)

private def box17503_11_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram246_run8 0 0 1 10 (62136645636465) false).map Grid.toRows)
private def box17503_11_gram246_left : Option (Grid 11) := box17503_11_gram246_leftRows.map Grid.ofRows
private theorem box17503_11_gram246_left_eq : splitChild? row17503Orientation.signs box17503_11_gram246_run8 0 0 1 10 (62136645636465) false = box17503_11_gram246_left := by decide +kernel

private def box17503_11_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram246_run8 0 0 1 10 (62136645636465) true).map Grid.toRows)
private def box17503_11_gram246_right : Option (Grid 11) := box17503_11_gram246_rightRows.map Grid.ofRows
private theorem box17503_11_gram246_right_eq : splitChild? row17503Orientation.signs box17503_11_gram246_run8 0 0 1 10 (62136645636465) true = box17503_11_gram246_right := by decide +kernel

private def box17503_11_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram246_left.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a27142a0a9803210729682a597a184a192a190a1a271a04121a0))).map Grid.toRows)
private def box17503_11_gram247_run0 : Option (Grid 11) := box17503_11_gram247_run0Rows.map Grid.ofRows
private theorem box17503_11_gram247_run0_eq : (box17503_11_gram246_left.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a27142a0a9803210729682a597a184a192a190a1a271a04121a0)) = box17503_11_gram247_run0 := by decide +kernel

private def box17503_11_gram247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram247_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a27142a0a98032107296))).map Grid.toRows)
private def box17503_11_gram247_run8 : Option (Grid 11) := box17503_11_gram247_run8Rows.map Grid.ofRows
private theorem box17503_11_gram247_run8_eq : (box17503_11_gram247_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a27142a0a98032107296)) = box17503_11_gram247_run8 := by decide +kernel

private def box17503_11_gram247_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram247_run8.bind (run row17503Orientation.signs 3 0x21a77296a285))).map Grid.toRows)
private def box17503_11_gram247_run16 : Option (Grid 11) := box17503_11_gram247_run16Rows.map Grid.ofRows
private theorem box17503_11_gram247_run16_eq : (box17503_11_gram247_run8.bind (run row17503Orientation.signs 3 0x21a77296a285)) = box17503_11_gram247_run16 := by decide +kernel

private theorem box17503_11_gram247_run : box17503_11_gram246_left.bind (run row17503Orientation.signs 19 0x21a77296a285824392a142a1a27142a0a9803210729682a597a184a192a190a1a271a04121a0) = box17503_11_gram247_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x21a77296a285824392a142a1a27142a0a9803210729682a597a184a192a190a1a271a04121a0 box17503_11_gram247_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x21a77296a285824392a142a1a27142a0a98032107296 box17503_11_gram247_run8_eq (box17503_11_gram247_run16_eq))

def box17503_11_gram247 : Tree 11 := .close 19 0x21a77296a285824392a142a1a27142a0a9803210729682a597a184a192a190a1a271a04121a0
private theorem box17503_11_gram247_checked : box17503_11_gram247.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram246_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram247_run (by decide +kernel)

private def box17503_11_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram246_right.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a142a14381a271a94142a021a091a87296718397a187a184a192a1a081a941))).map Grid.toRows)
private def box17503_11_gram248_run0 : Option (Grid 11) := box17503_11_gram248_run0Rows.map Grid.ofRows
private theorem box17503_11_gram248_run0_eq : (box17503_11_gram246_right.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a142a14381a271a94142a021a091a87296718397a187a184a192a1a081a941)) = box17503_11_gram248_run0 := by decide +kernel

private def box17503_11_gram248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram248_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a142a14381a271a94142a021a091a8))).map Grid.toRows)
private def box17503_11_gram248_run8 : Option (Grid 11) := box17503_11_gram248_run8Rows.map Grid.ofRows
private theorem box17503_11_gram248_run8_eq : (box17503_11_gram248_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a142a14381a271a94142a021a091a8)) = box17503_11_gram248_run8 := by decide +kernel

private def box17503_11_gram248_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram248_run8.bind (run row17503Orientation.signs 5 0x21a77296a285824397a1))).map Grid.toRows)
private def box17503_11_gram248_run16 : Option (Grid 11) := box17503_11_gram248_run16Rows.map Grid.ofRows
private theorem box17503_11_gram248_run16_eq : (box17503_11_gram248_run8.bind (run row17503Orientation.signs 5 0x21a77296a285824397a1)) = box17503_11_gram248_run16 := by decide +kernel

private theorem box17503_11_gram248_run : box17503_11_gram246_right.bind (run row17503Orientation.signs 21 0x21a77296a285824397a192a142a14381a271a94142a021a091a87296718397a187a184a192a1a081a941) = box17503_11_gram248_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a77296a285824397a192a142a14381a271a94142a021a091a87296718397a187a184a192a1a081a941 box17503_11_gram248_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a77296a285824397a192a142a14381a271a94142a021a091a8 box17503_11_gram248_run8_eq (box17503_11_gram248_run16_eq))

def box17503_11_gram248 : Tree 11 := .close 21 0x21a77296a285824397a192a142a14381a271a94142a021a091a87296718397a187a184a192a1a081a941
private theorem box17503_11_gram248_checked : box17503_11_gram248.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram246_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram248_run (by decide +kernel)

def box17503_11_gram246 : Tree 11 := .split 15 0x729692a1a980321021a090a1a041403197a14381718387a184a1a0818031 1 10 (62136645636465) box17503_11_gram247 box17503_11_gram248
private theorem box17503_11_gram246_checked : box17503_11_gram246.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram245_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram246_run box17503_11_gram246_left_eq box17503_11_gram246_right_eq box17503_11_gram247_checked box17503_11_gram248_checked

private def box17503_11_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram245_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_11_gram249_run0 : Option (Grid 11) := box17503_11_gram249_run0Rows.map Grid.ofRows
private theorem box17503_11_gram249_run0_eq : (box17503_11_gram245_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_11_gram249_run0 := by decide +kernel

private theorem box17503_11_gram249_run : box17503_11_gram245_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_11_gram249_run0 :=
  box17503_11_gram249_run0_eq

def box17503_11_gram249 : Tree 11 := .close 2 0xa0848431
private theorem box17503_11_gram249_checked : box17503_11_gram249.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram245_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram249_run (by decide +kernel)

def box17503_11_gram245 : Tree 11 := .split 3 0xa941903191a8 1 8 (175158244879040) box17503_11_gram246 box17503_11_gram249
private theorem box17503_11_gram245_checked : box17503_11_gram245.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram244_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram245_run box17503_11_gram245_left_eq box17503_11_gram245_right_eq box17503_11_gram246_checked box17503_11_gram249_checked

private def box17503_11_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram244_right.bind (run row17503Orientation.signs 2 0xa28582a5))).map Grid.toRows)
private def box17503_11_gram250_run0 : Option (Grid 11) := box17503_11_gram250_run0Rows.map Grid.ofRows
private theorem box17503_11_gram250_run0_eq : (box17503_11_gram244_right.bind (run row17503Orientation.signs 2 0xa28582a5)) = box17503_11_gram250_run0 := by decide +kernel

private theorem box17503_11_gram250_run : box17503_11_gram244_right.bind (run row17503Orientation.signs 2 0xa28582a5) = box17503_11_gram250_run0 :=
  box17503_11_gram250_run0_eq

private def box17503_11_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram250_run0 0 0 1 8 (175158244879040) false).map Grid.toRows)
private def box17503_11_gram250_left : Option (Grid 11) := box17503_11_gram250_leftRows.map Grid.ofRows
private theorem box17503_11_gram250_left_eq : splitChild? row17503Orientation.signs box17503_11_gram250_run0 0 0 1 8 (175158244879040) false = box17503_11_gram250_left := by decide +kernel

private def box17503_11_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram250_run0 0 0 1 8 (175158244879040) true).map Grid.toRows)
private def box17503_11_gram250_right : Option (Grid 11) := box17503_11_gram250_rightRows.map Grid.ofRows
private theorem box17503_11_gram250_right_eq : splitChild? row17503Orientation.signs box17503_11_gram250_run0 0 0 1 8 (175158244879040) true = box17503_11_gram250_right := by decide +kernel

private def box17503_11_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram250_left.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_11_gram251_run0 : Option (Grid 11) := box17503_11_gram251_run0Rows.map Grid.ofRows
private theorem box17503_11_gram251_run0_eq : (box17503_11_gram250_left.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_11_gram251_run0 := by decide +kernel

private theorem box17503_11_gram251_run : box17503_11_gram250_left.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_11_gram251_run0 :=
  box17503_11_gram251_run0_eq

private def box17503_11_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram251_run0 0 0 1 10 (62136645636465) false).map Grid.toRows)
private def box17503_11_gram251_left : Option (Grid 11) := box17503_11_gram251_leftRows.map Grid.ofRows
private theorem box17503_11_gram251_left_eq : splitChild? row17503Orientation.signs box17503_11_gram251_run0 0 0 1 10 (62136645636465) false = box17503_11_gram251_left := by decide +kernel

private def box17503_11_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram251_run0 0 0 1 10 (62136645636465) true).map Grid.toRows)
private def box17503_11_gram251_right : Option (Grid 11) := box17503_11_gram251_rightRows.map Grid.ofRows
private theorem box17503_11_gram251_right_eq : splitChild? row17503Orientation.signs box17503_11_gram251_run0 0 0 1 10 (62136645636465) true = box17503_11_gram251_right := by decide +kernel

private def box17503_11_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram251_left.bind (run row17503Orientation.signs 8 0xa04140314381a9419041918484a140a1))).map Grid.toRows)
private def box17503_11_gram252_run0 : Option (Grid 11) := box17503_11_gram252_run0Rows.map Grid.ofRows
private theorem box17503_11_gram252_run0_eq : (box17503_11_gram251_left.bind (run row17503Orientation.signs 8 0xa04140314381a9419041918484a140a1)) = box17503_11_gram252_run0 := by decide +kernel

private theorem box17503_11_gram252_run : box17503_11_gram251_left.bind (run row17503Orientation.signs 8 0xa04140314381a9419041918484a140a1) = box17503_11_gram252_run0 :=
  box17503_11_gram252_run0_eq

private def box17503_11_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram252_run0 0 0 8 10 (-161947168607979) false).map Grid.toRows)
private def box17503_11_gram252_left : Option (Grid 11) := box17503_11_gram252_leftRows.map Grid.ofRows
private theorem box17503_11_gram252_left_eq : splitChild? row17503Orientation.signs box17503_11_gram252_run0 0 0 8 10 (-161947168607979) false = box17503_11_gram252_left := by decide +kernel

private def box17503_11_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram252_run0 0 0 8 10 (-161947168607979) true).map Grid.toRows)
private def box17503_11_gram252_right : Option (Grid 11) := box17503_11_gram252_rightRows.map Grid.ofRows
private theorem box17503_11_gram252_right_eq : splitChild? row17503Orientation.signs box17503_11_gram252_run0 0 0 8 10 (-161947168607979) true = box17503_11_gram252_right := by decide +kernel

private def box17503_11_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram252_left.bind (run row17503Orientation.signs 2 0x90a191a8))).map Grid.toRows)
private def box17503_11_gram253_run0 : Option (Grid 11) := box17503_11_gram253_run0Rows.map Grid.ofRows
private theorem box17503_11_gram253_run0_eq : (box17503_11_gram252_left.bind (run row17503Orientation.signs 2 0x90a191a8)) = box17503_11_gram253_run0 := by decide +kernel

private theorem box17503_11_gram253_run : box17503_11_gram252_left.bind (run row17503Orientation.signs 2 0x90a191a8) = box17503_11_gram253_run0 :=
  box17503_11_gram253_run0_eq

private def box17503_11_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram253_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram253_left : Option (Grid 11) := box17503_11_gram253_leftRows.map Grid.ofRows
private theorem box17503_11_gram253_left_eq : splitChild? row17503Orientation.signs box17503_11_gram253_run0 0 0 1 8 (163049309957412) false = box17503_11_gram253_left := by decide +kernel

private def box17503_11_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram253_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram253_right : Option (Grid 11) := box17503_11_gram253_rightRows.map Grid.ofRows
private theorem box17503_11_gram253_right_eq : splitChild? row17503Orientation.signs box17503_11_gram253_run0 0 0 1 8 (163049309957412) true = box17503_11_gram253_right := by decide +kernel

private def box17503_11_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram253_left.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a25121a0a980512051a850a8a08190818031))).map Grid.toRows)
private def box17503_11_gram254_run0 : Option (Grid 11) := box17503_11_gram254_run0Rows.map Grid.ofRows
private theorem box17503_11_gram254_run0_eq : (box17503_11_gram253_left.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a25121a0a980512051a850a8a08190818031)) = box17503_11_gram254_run0 := by decide +kernel

private def box17503_11_gram254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram254_run0.bind (run row17503Orientation.signs 6 0x512021a9927697a172a1a251))).map Grid.toRows)
private def box17503_11_gram254_run8 : Option (Grid 11) := box17503_11_gram254_run8Rows.map Grid.ofRows
private theorem box17503_11_gram254_run8_eq : (box17503_11_gram254_run0.bind (run row17503Orientation.signs 6 0x512021a9927697a172a1a251)) = box17503_11_gram254_run8 := by decide +kernel

private theorem box17503_11_gram254_run : box17503_11_gram253_left.bind (run row17503Orientation.signs 14 0x512021a9927697a172a1a25121a0a980512051a850a8a08190818031) = box17503_11_gram254_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x512021a9927697a172a1a25121a0a980512051a850a8a08190818031 box17503_11_gram254_run0_eq (box17503_11_gram254_run8_eq)

def box17503_11_gram254 : Tree 11 := .close 14 0x512021a9927697a172a1a25121a0a980512051a850a8a08190818031
private theorem box17503_11_gram254_checked : box17503_11_gram254.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram253_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram254_run (by decide +kernel)

private def box17503_11_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram253_right.bind (run row17503Orientation.signs 8 0x21a77296927697a192a172a1a25121a0a980512051a850a8a08190818031))).map Grid.toRows)
private def box17503_11_gram255_run0 : Option (Grid 11) := box17503_11_gram255_run0Rows.map Grid.ofRows
private theorem box17503_11_gram255_run0_eq : (box17503_11_gram253_right.bind (run row17503Orientation.signs 8 0x21a77296927697a192a172a1a25121a0a980512051a850a8a08190818031)) = box17503_11_gram255_run0 := by decide +kernel

private def box17503_11_gram255_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram255_run0.bind (run row17503Orientation.signs 7 0x21a77296927697a192a172a1a251))).map Grid.toRows)
private def box17503_11_gram255_run8 : Option (Grid 11) := box17503_11_gram255_run8Rows.map Grid.ofRows
private theorem box17503_11_gram255_run8_eq : (box17503_11_gram255_run0.bind (run row17503Orientation.signs 7 0x21a77296927697a192a172a1a251)) = box17503_11_gram255_run8 := by decide +kernel

private theorem box17503_11_gram255_run : box17503_11_gram253_right.bind (run row17503Orientation.signs 15 0x21a77296927697a192a172a1a25121a0a980512051a850a8a08190818031) = box17503_11_gram255_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a77296927697a192a172a1a25121a0a980512051a850a8a08190818031 box17503_11_gram255_run0_eq (box17503_11_gram255_run8_eq)

def box17503_11_gram255 : Tree 11 := .close 15 0x21a77296927697a192a172a1a25121a0a980512051a850a8a08190818031
private theorem box17503_11_gram255_checked : box17503_11_gram255.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram253_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram255_run (by decide +kernel)

def box17503_11_gram253 : Tree 11 := .split 2 0x90a191a8 1 8 (163049309957412) box17503_11_gram254 box17503_11_gram255
private theorem box17503_11_gram253_checked : box17503_11_gram253.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram252_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram253_run box17503_11_gram253_left_eq box17503_11_gram253_right_eq box17503_11_gram254_checked box17503_11_gram255_checked

private def box17503_11_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram252_right.bind (run row17503Orientation.signs 2 0x512050a8))).map Grid.toRows)
private def box17503_11_gram256_run0 : Option (Grid 11) := box17503_11_gram256_run0Rows.map Grid.ofRows
private theorem box17503_11_gram256_run0_eq : (box17503_11_gram252_right.bind (run row17503Orientation.signs 2 0x512050a8)) = box17503_11_gram256_run0 := by decide +kernel

private theorem box17503_11_gram256_run : box17503_11_gram252_right.bind (run row17503Orientation.signs 2 0x512050a8) = box17503_11_gram256_run0 :=
  box17503_11_gram256_run0_eq

private def box17503_11_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram256_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram256_left : Option (Grid 11) := box17503_11_gram256_leftRows.map Grid.ofRows
private theorem box17503_11_gram256_left_eq : splitChild? row17503Orientation.signs box17503_11_gram256_run0 0 0 1 8 (163049309957412) false = box17503_11_gram256_left := by decide +kernel

private def box17503_11_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram256_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram256_right : Option (Grid 11) := box17503_11_gram256_rightRows.map Grid.ofRows
private theorem box17503_11_gram256_right_eq : splitChild? row17503Orientation.signs box17503_11_gram256_run0 0 0 1 8 (163049309957412) true = box17503_11_gram256_right := by decide +kernel

private def box17503_11_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram256_left.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a98051a890a1a0818031))).map Grid.toRows)
private def box17503_11_gram257_run0 : Option (Grid 11) := box17503_11_gram257_run0Rows.map Grid.ofRows
private theorem box17503_11_gram257_run0_eq : (box17503_11_gram256_left.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a98051a890a1a0818031)) = box17503_11_gram257_run0 := by decide +kernel

private def box17503_11_gram257_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram257_run0.bind (run row17503Orientation.signs 3 0x21a7729697a1))).map Grid.toRows)
private def box17503_11_gram257_run8 : Option (Grid 11) := box17503_11_gram257_run8Rows.map Grid.ofRows
private theorem box17503_11_gram257_run8_eq : (box17503_11_gram257_run0.bind (run row17503Orientation.signs 3 0x21a7729697a1)) = box17503_11_gram257_run8 := by decide +kernel

private theorem box17503_11_gram257_run : box17503_11_gram256_left.bind (run row17503Orientation.signs 11 0x21a7729697a192a1a25121a0a98051a890a1a0818031) = box17503_11_gram257_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x21a7729697a192a1a25121a0a98051a890a1a0818031 box17503_11_gram257_run0_eq (box17503_11_gram257_run8_eq)

def box17503_11_gram257 : Tree 11 := .close 11 0x21a7729697a192a1a25121a0a98051a890a1a0818031
private theorem box17503_11_gram257_checked : box17503_11_gram257.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram256_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram257_run (by decide +kernel)

private def box17503_11_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram256_right.bind (run row17503Orientation.signs 8 0x75a1752121a0512021a97296927697a192a172a1a25121a0a980512051a850a89184908484a190a140a1a08184318031))).map Grid.toRows)
private def box17503_11_gram258_run0 : Option (Grid 11) := box17503_11_gram258_run0Rows.map Grid.ofRows
private theorem box17503_11_gram258_run0_eq : (box17503_11_gram256_right.bind (run row17503Orientation.signs 8 0x75a1752121a0512021a97296927697a192a172a1a25121a0a980512051a850a89184908484a190a140a1a08184318031)) = box17503_11_gram258_run0 := by decide +kernel

private def box17503_11_gram258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram258_run0.bind (run row17503Orientation.signs 8 0x75a1752121a0512021a97296927697a192a172a1a25121a0a980512051a850a8))).map Grid.toRows)
private def box17503_11_gram258_run8 : Option (Grid 11) := box17503_11_gram258_run8Rows.map Grid.ofRows
private theorem box17503_11_gram258_run8_eq : (box17503_11_gram258_run0.bind (run row17503Orientation.signs 8 0x75a1752121a0512021a97296927697a192a172a1a25121a0a980512051a850a8)) = box17503_11_gram258_run8 := by decide +kernel

private def box17503_11_gram258_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram258_run8.bind (run row17503Orientation.signs 8 0x75a1752121a0512021a97296927697a1))).map Grid.toRows)
private def box17503_11_gram258_run16 : Option (Grid 11) := box17503_11_gram258_run16Rows.map Grid.ofRows
private theorem box17503_11_gram258_run16_eq : (box17503_11_gram258_run8.bind (run row17503Orientation.signs 8 0x75a1752121a0512021a97296927697a1)) = box17503_11_gram258_run16 := by decide +kernel

private theorem box17503_11_gram258_run : box17503_11_gram256_right.bind (run row17503Orientation.signs 24 0x75a1752121a0512021a97296927697a192a172a1a25121a0a980512051a850a89184908484a190a140a1a08184318031) = box17503_11_gram258_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x75a1752121a0512021a97296927697a192a172a1a25121a0a980512051a850a89184908484a190a140a1a08184318031 box17503_11_gram258_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x75a1752121a0512021a97296927697a192a172a1a25121a0a980512051a850a8 box17503_11_gram258_run8_eq (box17503_11_gram258_run16_eq))

def box17503_11_gram258 : Tree 11 := .close 24 0x75a1752121a0512021a97296927697a192a172a1a25121a0a980512051a850a89184908484a190a140a1a08184318031
private theorem box17503_11_gram258_checked : box17503_11_gram258.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram256_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram258_run (by decide +kernel)

def box17503_11_gram256 : Tree 11 := .split 2 0x512050a8 1 8 (163049309957412) box17503_11_gram257 box17503_11_gram258
private theorem box17503_11_gram256_checked : box17503_11_gram256.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram252_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram256_run box17503_11_gram256_left_eq box17503_11_gram256_right_eq box17503_11_gram257_checked box17503_11_gram258_checked

def box17503_11_gram252 : Tree 11 := .split 8 0xa04140314381a9419041918484a140a1 8 10 (-161947168607979) box17503_11_gram253 box17503_11_gram256
private theorem box17503_11_gram252_checked : box17503_11_gram252.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram251_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram252_run box17503_11_gram252_left_eq box17503_11_gram252_right_eq box17503_11_gram253_checked box17503_11_gram256_checked

private def box17503_11_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram251_right.bind (run row17503Orientation.signs 8 0xa04140314381904191a884a140a1a081))).map Grid.toRows)
private def box17503_11_gram259_run0 : Option (Grid 11) := box17503_11_gram259_run0Rows.map Grid.ofRows
private theorem box17503_11_gram259_run0_eq : (box17503_11_gram251_right.bind (run row17503Orientation.signs 8 0xa04140314381904191a884a140a1a081)) = box17503_11_gram259_run0 := by decide +kernel

private theorem box17503_11_gram259_run : box17503_11_gram251_right.bind (run row17503Orientation.signs 8 0xa04140314381904191a884a140a1a081) = box17503_11_gram259_run0 :=
  box17503_11_gram259_run0_eq

private def box17503_11_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram259_run0 0 0 8 10 (-161947168607979) false).map Grid.toRows)
private def box17503_11_gram259_left : Option (Grid 11) := box17503_11_gram259_leftRows.map Grid.ofRows
private theorem box17503_11_gram259_left_eq : splitChild? row17503Orientation.signs box17503_11_gram259_run0 0 0 8 10 (-161947168607979) false = box17503_11_gram259_left := by decide +kernel

private def box17503_11_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram259_run0 0 0 8 10 (-161947168607979) true).map Grid.toRows)
private def box17503_11_gram259_right : Option (Grid 11) := box17503_11_gram259_rightRows.map Grid.ofRows
private theorem box17503_11_gram259_right_eq : splitChild? row17503Orientation.signs box17503_11_gram259_run0 0 0 8 10 (-161947168607979) true = box17503_11_gram259_right := by decide +kernel

private def box17503_11_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram259_left.bind (run row17503Orientation.signs 8 0x321021a0a0414031438184a190a1a981a081))).map Grid.toRows)
private def box17503_11_gram260_run0 : Option (Grid 11) := box17503_11_gram260_run0Rows.map Grid.ofRows
private theorem box17503_11_gram260_run0_eq : (box17503_11_gram259_left.bind (run row17503Orientation.signs 8 0x321021a0a0414031438184a190a1a981a081)) = box17503_11_gram260_run0 := by decide +kernel

private def box17503_11_gram260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram260_run0.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_11_gram260_run8 : Option (Grid 11) := box17503_11_gram260_run8Rows.map Grid.ofRows
private theorem box17503_11_gram260_run8_eq : (box17503_11_gram260_run0.bind (run row17503Orientation.signs 1 0x3210)) = box17503_11_gram260_run8 := by decide +kernel

private theorem box17503_11_gram260_run : box17503_11_gram259_left.bind (run row17503Orientation.signs 9 0x321021a0a0414031438184a190a1a981a081) = box17503_11_gram260_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x321021a0a0414031438184a190a1a981a081 box17503_11_gram260_run0_eq (box17503_11_gram260_run8_eq)

private def box17503_11_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram260_run8 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram260_left : Option (Grid 11) := box17503_11_gram260_leftRows.map Grid.ofRows
private theorem box17503_11_gram260_left_eq : splitChild? row17503Orientation.signs box17503_11_gram260_run8 0 0 1 8 (163049309957412) false = box17503_11_gram260_left := by decide +kernel

private def box17503_11_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram260_run8 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram260_right : Option (Grid 11) := box17503_11_gram260_rightRows.map Grid.ofRows
private theorem box17503_11_gram260_right_eq : splitChild? row17503Orientation.signs box17503_11_gram260_run8 0 0 1 8 (163049309957412) true = box17503_11_gram260_right := by decide +kernel

private def box17503_11_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram260_left.bind (run row17503Orientation.signs 8 0xa08550a2a271a25121a0512050a87296a28597a192a1a251a0418231403121a0a980512051a850a8718387a14381a08190818031))).map Grid.toRows)
private def box17503_11_gram261_run0 : Option (Grid 11) := box17503_11_gram261_run0Rows.map Grid.ofRows
private theorem box17503_11_gram261_run0_eq : (box17503_11_gram260_left.bind (run row17503Orientation.signs 8 0xa08550a2a271a25121a0512050a87296a28597a192a1a251a0418231403121a0a980512051a850a8718387a14381a08190818031)) = box17503_11_gram261_run0 := by decide +kernel

private def box17503_11_gram261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram261_run0.bind (run row17503Orientation.signs 8 0xa08550a2a271a25121a0512050a87296a28597a192a1a251a0418231403121a0a9805120))).map Grid.toRows)
private def box17503_11_gram261_run8 : Option (Grid 11) := box17503_11_gram261_run8Rows.map Grid.ofRows
private theorem box17503_11_gram261_run8_eq : (box17503_11_gram261_run0.bind (run row17503Orientation.signs 8 0xa08550a2a271a25121a0512050a87296a28597a192a1a251a0418231403121a0a9805120)) = box17503_11_gram261_run8 := by decide +kernel

private def box17503_11_gram261_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram261_run8.bind (run row17503Orientation.signs 8 0xa08550a2a271a25121a0512050a87296a28597a1))).map Grid.toRows)
private def box17503_11_gram261_run16 : Option (Grid 11) := box17503_11_gram261_run16Rows.map Grid.ofRows
private theorem box17503_11_gram261_run16_eq : (box17503_11_gram261_run8.bind (run row17503Orientation.signs 8 0xa08550a2a271a25121a0512050a87296a28597a1)) = box17503_11_gram261_run16 := by decide +kernel

private def box17503_11_gram261_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram261_run16.bind (run row17503Orientation.signs 2 0xa08550a2))).map Grid.toRows)
private def box17503_11_gram261_run24 : Option (Grid 11) := box17503_11_gram261_run24Rows.map Grid.ofRows
private theorem box17503_11_gram261_run24_eq : (box17503_11_gram261_run16.bind (run row17503Orientation.signs 2 0xa08550a2)) = box17503_11_gram261_run24 := by decide +kernel

private theorem box17503_11_gram261_run : box17503_11_gram260_left.bind (run row17503Orientation.signs 26 0xa08550a2a271a25121a0512050a87296a28597a192a1a251a0418231403121a0a980512051a850a8718387a14381a08190818031) = box17503_11_gram261_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa08550a2a271a25121a0512050a87296a28597a192a1a251a0418231403121a0a980512051a850a8718387a14381a08190818031 box17503_11_gram261_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa08550a2a271a25121a0512050a87296a28597a192a1a251a0418231403121a0a9805120 box17503_11_gram261_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa08550a2a271a25121a0512050a87296a28597a1 box17503_11_gram261_run16_eq (box17503_11_gram261_run24_eq)))

def box17503_11_gram261 : Tree 11 := .close 26 0xa08550a2a271a25121a0512050a87296a28597a192a1a251a0418231403121a0a980512051a850a8718387a14381a08190818031
private theorem box17503_11_gram261_checked : box17503_11_gram261.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram260_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram261_run (by decide +kernel)

private def box17503_11_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram260_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a0512091a851a850a8718387a1a0818031))).map Grid.toRows)
private def box17503_11_gram262_run0 : Option (Grid 11) := box17503_11_gram262_run0Rows.map Grid.ofRows
private theorem box17503_11_gram262_run0_eq : (box17503_11_gram260_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a0512091a851a850a8718387a1a0818031)) = box17503_11_gram262_run0 := by decide +kernel

private def box17503_11_gram262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram262_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a251a94121a0))).map Grid.toRows)
private def box17503_11_gram262_run8 : Option (Grid 11) := box17503_11_gram262_run8Rows.map Grid.ofRows
private theorem box17503_11_gram262_run8_eq : (box17503_11_gram262_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a251a94121a0)) = box17503_11_gram262_run8 := by decide +kernel

private theorem box17503_11_gram262_run : box17503_11_gram260_right.bind (run row17503Orientation.signs 15 0x927697a192a172a1a251a94121a0512091a851a850a8718387a1a0818031) = box17503_11_gram262_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x927697a192a172a1a251a94121a0512091a851a850a8718387a1a0818031 box17503_11_gram262_run0_eq (box17503_11_gram262_run8_eq)

def box17503_11_gram262 : Tree 11 := .close 15 0x927697a192a172a1a251a94121a0512091a851a850a8718387a1a0818031
private theorem box17503_11_gram262_checked : box17503_11_gram262.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram260_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram262_run (by decide +kernel)

def box17503_11_gram260 : Tree 11 := .split 9 0x321021a0a0414031438184a190a1a981a081 1 8 (163049309957412) box17503_11_gram261 box17503_11_gram262
private theorem box17503_11_gram260_checked : box17503_11_gram260.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram259_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram260_run box17503_11_gram260_left_eq box17503_11_gram260_right_eq box17503_11_gram261_checked box17503_11_gram262_checked

private theorem box17503_11_gram263_run : box17503_11_gram259_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram259_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram259_right

private def box17503_11_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram259_right 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram263_left : Option (Grid 11) := box17503_11_gram263_leftRows.map Grid.ofRows
private theorem box17503_11_gram263_left_eq : splitChild? row17503Orientation.signs box17503_11_gram259_right 0 0 1 8 (163049309957412) false = box17503_11_gram263_left := by decide +kernel

private def box17503_11_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram259_right 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram263_right : Option (Grid 11) := box17503_11_gram263_rightRows.map Grid.ofRows
private theorem box17503_11_gram263_right_eq : splitChild? row17503Orientation.signs box17503_11_gram259_right 0 0 1 8 (163049309957412) true = box17503_11_gram263_right := by decide +kernel

private def box17503_11_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram263_left.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a28590a182a0a98090a1a981a0818031))).map Grid.toRows)
private def box17503_11_gram264_run0 : Option (Grid 11) := box17503_11_gram264_run0Rows.map Grid.ofRows
private theorem box17503_11_gram264_run0_eq : (box17503_11_gram263_left.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a28590a182a0a98090a1a981a0818031)) = box17503_11_gram264_run0 := by decide +kernel

private def box17503_11_gram264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram264_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a121a0a980))).map Grid.toRows)
private def box17503_11_gram264_run8 : Option (Grid 11) := box17503_11_gram264_run8Rows.map Grid.ofRows
private theorem box17503_11_gram264_run8_eq : (box17503_11_gram264_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a121a0a980)) = box17503_11_gram264_run8 := by decide +kernel

private theorem box17503_11_gram264_run : box17503_11_gram263_left.bind (run row17503Orientation.signs 14 0x927697a192a172a121a0a980a28590a182a0a98090a1a981a0818031) = box17503_11_gram264_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x927697a192a172a121a0a980a28590a182a0a98090a1a981a0818031 box17503_11_gram264_run0_eq (box17503_11_gram264_run8_eq)

def box17503_11_gram264 : Tree 11 := .close 14 0x927697a192a172a121a0a980a28590a182a0a98090a1a981a0818031
private theorem box17503_11_gram264_checked : box17503_11_gram264.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram263_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram264_run (by decide +kernel)

private def box17503_11_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram263_right.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a172a1a271a251823121a0a9805120321050a8729697a192a19081a941a341a041403121a091a851a890a1a981a3814381a08184318031))).map Grid.toRows)
private def box17503_11_gram265_run0 : Option (Grid 11) := box17503_11_gram265_run0Rows.map Grid.ofRows
private theorem box17503_11_gram265_run0_eq : (box17503_11_gram263_right.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a172a1a271a251823121a0a9805120321050a8729697a192a19081a941a341a041403121a091a851a890a1a981a3814381a08184318031)) = box17503_11_gram265_run0 := by decide +kernel

private def box17503_11_gram265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram265_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a172a1a271a251823121a0a9805120321050a8729697a192a19081a941a341a041403121a091a8))).map Grid.toRows)
private def box17503_11_gram265_run8 : Option (Grid 11) := box17503_11_gram265_run8Rows.map Grid.ofRows
private theorem box17503_11_gram265_run8_eq : (box17503_11_gram265_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a172a1a271a251823121a0a9805120321050a8729697a192a19081a941a341a041403121a091a8)) = box17503_11_gram265_run8 := by decide +kernel

private def box17503_11_gram265_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram265_run8.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a172a1a271a251823121a0a9805120321050a8729697a1))).map Grid.toRows)
private def box17503_11_gram265_run16 : Option (Grid 11) := box17503_11_gram265_run16Rows.map Grid.ofRows
private theorem box17503_11_gram265_run16_eq : (box17503_11_gram265_run8.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a172a1a271a251823121a0a9805120321050a8729697a1)) = box17503_11_gram265_run16 := by decide +kernel

private def box17503_11_gram265_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram265_run16.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a172a1a271a251))).map Grid.toRows)
private def box17503_11_gram265_run24 : Option (Grid 11) := box17503_11_gram265_run24Rows.map Grid.ofRows
private theorem box17503_11_gram265_run24_eq : (box17503_11_gram265_run16.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a172a1a271a251)) = box17503_11_gram265_run24 := by decide +kernel

private def box17503_11_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram265_run24.bind (run row17503Orientation.signs 4 0x321021a932a821a7))).map Grid.toRows)
private def box17503_11_gram265_run32 : Option (Grid 11) := box17503_11_gram265_run32Rows.map Grid.ofRows
private theorem box17503_11_gram265_run32_eq : (box17503_11_gram265_run24.bind (run row17503Orientation.signs 4 0x321021a932a821a7)) = box17503_11_gram265_run32 := by decide +kernel

private theorem box17503_11_gram265_run : box17503_11_gram263_right.bind (run row17503Orientation.signs 36 0x321021a932a821a77296927682a5a28592a172a1a271a251823121a0a9805120321050a8729697a192a19081a941a341a041403121a091a851a890a1a981a3814381a08184318031) = box17503_11_gram265_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x321021a932a821a77296927682a5a28592a172a1a271a251823121a0a9805120321050a8729697a192a19081a941a341a041403121a091a851a890a1a981a3814381a08184318031 box17503_11_gram265_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x321021a932a821a77296927682a5a28592a172a1a271a251823121a0a9805120321050a8729697a192a19081a941a341a041403121a091a8 box17503_11_gram265_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x321021a932a821a77296927682a5a28592a172a1a271a251823121a0a9805120321050a8729697a1 box17503_11_gram265_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x321021a932a821a77296927682a5a28592a172a1a271a251 box17503_11_gram265_run24_eq (box17503_11_gram265_run32_eq))))

def box17503_11_gram265 : Tree 11 := .close 36 0x321021a932a821a77296927682a5a28592a172a1a271a251823121a0a9805120321050a8729697a192a19081a941a341a041403121a091a851a890a1a981a3814381a08184318031
private theorem box17503_11_gram265_checked : box17503_11_gram265.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram263_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram265_run (by decide +kernel)

def box17503_11_gram263 : Tree 11 := .split 0 0x0 1 8 (163049309957412) box17503_11_gram264 box17503_11_gram265
private theorem box17503_11_gram263_checked : box17503_11_gram263.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram259_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram263_run box17503_11_gram263_left_eq box17503_11_gram263_right_eq box17503_11_gram264_checked box17503_11_gram265_checked

def box17503_11_gram259 : Tree 11 := .split 8 0xa04140314381904191a884a140a1a081 8 10 (-161947168607979) box17503_11_gram260 box17503_11_gram263
private theorem box17503_11_gram259_checked : box17503_11_gram259.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram251_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram259_run box17503_11_gram259_left_eq box17503_11_gram259_right_eq box17503_11_gram260_checked box17503_11_gram263_checked

def box17503_11_gram251 : Tree 11 := .split 2 0xa0818031 1 10 (62136645636465) box17503_11_gram252 box17503_11_gram259
private theorem box17503_11_gram251_checked : box17503_11_gram251.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram250_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram251_run box17503_11_gram251_left_eq box17503_11_gram251_right_eq box17503_11_gram252_checked box17503_11_gram259_checked

private def box17503_11_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram250_right.bind (run row17503Orientation.signs 8 0x321021a0a980908490a1a04140314381a941904191a884a140a1a08184318031))).map Grid.toRows)
private def box17503_11_gram266_run0 : Option (Grid 11) := box17503_11_gram266_run0Rows.map Grid.ofRows
private theorem box17503_11_gram266_run0_eq : (box17503_11_gram250_right.bind (run row17503Orientation.signs 8 0x321021a0a980908490a1a04140314381a941904191a884a140a1a08184318031)) = box17503_11_gram266_run0 := by decide +kernel

private def box17503_11_gram266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram266_run0.bind (run row17503Orientation.signs 8 0x321021a0a980908490a1a04140314381))).map Grid.toRows)
private def box17503_11_gram266_run8 : Option (Grid 11) := box17503_11_gram266_run8Rows.map Grid.ofRows
private theorem box17503_11_gram266_run8_eq : (box17503_11_gram266_run0.bind (run row17503Orientation.signs 8 0x321021a0a980908490a1a04140314381)) = box17503_11_gram266_run8 := by decide +kernel

private theorem box17503_11_gram266_run : box17503_11_gram250_right.bind (run row17503Orientation.signs 16 0x321021a0a980908490a1a04140314381a941904191a884a140a1a08184318031) = box17503_11_gram266_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x321021a0a980908490a1a04140314381a941904191a884a140a1a08184318031 box17503_11_gram266_run0_eq (box17503_11_gram266_run8_eq)

private def box17503_11_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram266_run8 0 0 1 10 (62136645636465) false).map Grid.toRows)
private def box17503_11_gram266_left : Option (Grid 11) := box17503_11_gram266_leftRows.map Grid.ofRows
private theorem box17503_11_gram266_left_eq : splitChild? row17503Orientation.signs box17503_11_gram266_run8 0 0 1 10 (62136645636465) false = box17503_11_gram266_left := by decide +kernel

private def box17503_11_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram266_run8 0 0 1 10 (62136645636465) true).map Grid.toRows)
private def box17503_11_gram266_right : Option (Grid 11) := box17503_11_gram266_rightRows.map Grid.ofRows
private theorem box17503_11_gram266_right_eq : splitChild? row17503Orientation.signs box17503_11_gram266_run8 0 0 1 10 (62136645636465) true = box17503_11_gram266_right := by decide +kernel

private def box17503_11_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram266_left.bind (run row17503Orientation.signs 8 0xa271a280213032a8729682a5a28592a1a271823121a0a980a31032107296908497a184a192a1a04121a0))).map Grid.toRows)
private def box17503_11_gram267_run0 : Option (Grid 11) := box17503_11_gram267_run0Rows.map Grid.ofRows
private theorem box17503_11_gram267_run0_eq : (box17503_11_gram266_left.bind (run row17503Orientation.signs 8 0xa271a280213032a8729682a5a28592a1a271823121a0a980a31032107296908497a184a192a1a04121a0)) = box17503_11_gram267_run0 := by decide +kernel

private def box17503_11_gram267_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram267_run0.bind (run row17503Orientation.signs 8 0xa271a280213032a8729682a5a28592a1a271823121a0a980a310))).map Grid.toRows)
private def box17503_11_gram267_run8 : Option (Grid 11) := box17503_11_gram267_run8Rows.map Grid.ofRows
private theorem box17503_11_gram267_run8_eq : (box17503_11_gram267_run0.bind (run row17503Orientation.signs 8 0xa271a280213032a8729682a5a28592a1a271823121a0a980a310)) = box17503_11_gram267_run8 := by decide +kernel

private def box17503_11_gram267_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram267_run8.bind (run row17503Orientation.signs 5 0xa271a280213032a87296))).map Grid.toRows)
private def box17503_11_gram267_run16 : Option (Grid 11) := box17503_11_gram267_run16Rows.map Grid.ofRows
private theorem box17503_11_gram267_run16_eq : (box17503_11_gram267_run8.bind (run row17503Orientation.signs 5 0xa271a280213032a87296)) = box17503_11_gram267_run16 := by decide +kernel

private theorem box17503_11_gram267_run : box17503_11_gram266_left.bind (run row17503Orientation.signs 21 0xa271a280213032a8729682a5a28592a1a271823121a0a980a31032107296908497a184a192a1a04121a0) = box17503_11_gram267_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa271a280213032a8729682a5a28592a1a271823121a0a980a31032107296908497a184a192a1a04121a0 box17503_11_gram267_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa271a280213032a8729682a5a28592a1a271823121a0a980a310 box17503_11_gram267_run8_eq (box17503_11_gram267_run16_eq))

def box17503_11_gram267 : Tree 11 := .close 21 0xa271a280213032a8729682a5a28592a1a271823121a0a980a31032107296908497a184a192a1a04121a0
private theorem box17503_11_gram267_checked : box17503_11_gram267.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram266_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram267_run (by decide +kernel)

private def box17503_11_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram266_right.bind (run row17503Orientation.signs 8 0xa852a2718231321021a7729682a5a28592a1a271a941823121a091a8729697a192a1a081a941))).map Grid.toRows)
private def box17503_11_gram268_run0 : Option (Grid 11) := box17503_11_gram268_run0Rows.map Grid.ofRows
private theorem box17503_11_gram268_run0_eq : (box17503_11_gram266_right.bind (run row17503Orientation.signs 8 0xa852a2718231321021a7729682a5a28592a1a271a941823121a091a8729697a192a1a081a941)) = box17503_11_gram268_run0 := by decide +kernel

private def box17503_11_gram268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram268_run0.bind (run row17503Orientation.signs 8 0xa852a2718231321021a7729682a5a28592a1a271a941))).map Grid.toRows)
private def box17503_11_gram268_run8 : Option (Grid 11) := box17503_11_gram268_run8Rows.map Grid.ofRows
private theorem box17503_11_gram268_run8_eq : (box17503_11_gram268_run0.bind (run row17503Orientation.signs 8 0xa852a2718231321021a7729682a5a28592a1a271a941)) = box17503_11_gram268_run8 := by decide +kernel

private def box17503_11_gram268_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram268_run8.bind (run row17503Orientation.signs 3 0xa852a2718231))).map Grid.toRows)
private def box17503_11_gram268_run16 : Option (Grid 11) := box17503_11_gram268_run16Rows.map Grid.ofRows
private theorem box17503_11_gram268_run16_eq : (box17503_11_gram268_run8.bind (run row17503Orientation.signs 3 0xa852a2718231)) = box17503_11_gram268_run16 := by decide +kernel

private theorem box17503_11_gram268_run : box17503_11_gram266_right.bind (run row17503Orientation.signs 19 0xa852a2718231321021a7729682a5a28592a1a271a941823121a091a8729697a192a1a081a941) = box17503_11_gram268_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa852a2718231321021a7729682a5a28592a1a271a941823121a091a8729697a192a1a081a941 box17503_11_gram268_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa852a2718231321021a7729682a5a28592a1a271a941 box17503_11_gram268_run8_eq (box17503_11_gram268_run16_eq))

def box17503_11_gram268 : Tree 11 := .close 19 0xa852a2718231321021a7729682a5a28592a1a271a941823121a091a8729697a192a1a081a941
private theorem box17503_11_gram268_checked : box17503_11_gram268.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram266_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram268_run (by decide +kernel)

def box17503_11_gram266 : Tree 11 := .split 16 0x321021a0a980908490a1a04140314381a941904191a884a140a1a08184318031 1 10 (62136645636465) box17503_11_gram267 box17503_11_gram268
private theorem box17503_11_gram266_checked : box17503_11_gram266.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram250_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram266_run box17503_11_gram266_left_eq box17503_11_gram266_right_eq box17503_11_gram267_checked box17503_11_gram268_checked

def box17503_11_gram250 : Tree 11 := .split 2 0xa28582a5 1 8 (175158244879040) box17503_11_gram251 box17503_11_gram266
private theorem box17503_11_gram250_checked : box17503_11_gram250.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram244_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram250_run box17503_11_gram250_left_eq box17503_11_gram250_right_eq box17503_11_gram251_checked box17503_11_gram266_checked

def box17503_11_gram244 : Tree 11 := .split 0 0x0 8 10 (-174423483979418) box17503_11_gram245 box17503_11_gram250
private theorem box17503_11_gram244_checked : box17503_11_gram244.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram243_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram244_run box17503_11_gram244_left_eq box17503_11_gram244_right_eq box17503_11_gram245_checked box17503_11_gram250_checked

private def box17503_11_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram243_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_11_gram269_run0 : Option (Grid 11) := box17503_11_gram269_run0Rows.map Grid.ofRows
private theorem box17503_11_gram269_run0_eq : (box17503_11_gram243_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_11_gram269_run0 := by decide +kernel

private theorem box17503_11_gram269_run : box17503_11_gram243_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_11_gram269_run0 :=
  box17503_11_gram269_run0_eq

private def box17503_11_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram269_run0 0 0 8 10 (-174423483979418) false).map Grid.toRows)
private def box17503_11_gram269_left : Option (Grid 11) := box17503_11_gram269_leftRows.map Grid.ofRows
private theorem box17503_11_gram269_left_eq : splitChild? row17503Orientation.signs box17503_11_gram269_run0 0 0 8 10 (-174423483979418) false = box17503_11_gram269_left := by decide +kernel

private def box17503_11_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram269_run0 0 0 8 10 (-174423483979418) true).map Grid.toRows)
private def box17503_11_gram269_right : Option (Grid 11) := box17503_11_gram269_rightRows.map Grid.ofRows
private theorem box17503_11_gram269_right_eq : splitChild? row17503Orientation.signs box17503_11_gram269_run0 0 0 8 10 (-174423483979418) true = box17503_11_gram269_right := by decide +kernel

private def box17503_11_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram269_left.bind (run row17503Orientation.signs 8 0x864286a18231a62142802130321061a932a8a296427682a5a285824392a172a1a671a271726142a021a0321061a972964296a285824392a1a67142a021a0a310321061a9429697a174a192a1a671a041403121a0a398a69761949783718340a143919381a081a0418031403184a964a981a9748343919381a941934191a887a184a1))).map Grid.toRows)
private def box17503_11_gram270_run0 : Option (Grid 11) := box17503_11_gram270_run0Rows.map Grid.ofRows
private theorem box17503_11_gram270_run0_eq : (box17503_11_gram269_left.bind (run row17503Orientation.signs 8 0x864286a18231a62142802130321061a932a8a296427682a5a285824392a172a1a671a271726142a021a0321061a972964296a285824392a1a67142a021a0a310321061a9429697a174a192a1a671a041403121a0a398a69761949783718340a143919381a081a0418031403184a964a981a9748343919381a941934191a887a184a1)) = box17503_11_gram270_run0 := by decide +kernel

private def box17503_11_gram270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram270_run0.bind (run row17503Orientation.signs 8 0x864286a18231a62142802130321061a932a8a296427682a5a285824392a172a1a671a271726142a021a0321061a972964296a285824392a1a67142a021a0a310321061a9429697a174a192a1a671a041403121a0a398a69761949783718340a143919381a081a0418031403184a964a981a9))).map Grid.toRows)
private def box17503_11_gram270_run8 : Option (Grid 11) := box17503_11_gram270_run8Rows.map Grid.ofRows
private theorem box17503_11_gram270_run8_eq : (box17503_11_gram270_run0.bind (run row17503Orientation.signs 8 0x864286a18231a62142802130321061a932a8a296427682a5a285824392a172a1a671a271726142a021a0321061a972964296a285824392a1a67142a021a0a310321061a9429697a174a192a1a671a041403121a0a398a69761949783718340a143919381a081a0418031403184a964a981a9)) = box17503_11_gram270_run8 := by decide +kernel

private def box17503_11_gram270_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram270_run8.bind (run row17503Orientation.signs 8 0x864286a18231a62142802130321061a932a8a296427682a5a285824392a172a1a671a271726142a021a0321061a972964296a285824392a1a67142a021a0a310321061a9429697a174a192a1a671a041403121a0a398a69761949783718340a14391))).map Grid.toRows)
private def box17503_11_gram270_run16 : Option (Grid 11) := box17503_11_gram270_run16Rows.map Grid.ofRows
private theorem box17503_11_gram270_run16_eq : (box17503_11_gram270_run8.bind (run row17503Orientation.signs 8 0x864286a18231a62142802130321061a932a8a296427682a5a285824392a172a1a671a271726142a021a0321061a972964296a285824392a1a67142a021a0a310321061a9429697a174a192a1a671a041403121a0a398a69761949783718340a14391)) = box17503_11_gram270_run16 := by decide +kernel

private def box17503_11_gram270_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram270_run16.bind (run row17503Orientation.signs 8 0x864286a18231a62142802130321061a932a8a296427682a5a285824392a172a1a671a271726142a021a0321061a972964296a285824392a1a67142a021a0a310321061a9429697a174a192a1a671a0414031))).map Grid.toRows)
private def box17503_11_gram270_run24 : Option (Grid 11) := box17503_11_gram270_run24Rows.map Grid.ofRows
private theorem box17503_11_gram270_run24_eq : (box17503_11_gram270_run16.bind (run row17503Orientation.signs 8 0x864286a18231a62142802130321061a932a8a296427682a5a285824392a172a1a671a271726142a021a0321061a972964296a285824392a1a67142a021a0a310321061a9429697a174a192a1a671a0414031)) = box17503_11_gram270_run24 := by decide +kernel

private def box17503_11_gram270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram270_run24.bind (run row17503Orientation.signs 8 0x864286a18231a62142802130321061a932a8a296427682a5a285824392a172a1a671a271726142a021a0321061a972964296a285824392a1a67142a021a0a3103210))).map Grid.toRows)
private def box17503_11_gram270_run32 : Option (Grid 11) := box17503_11_gram270_run32Rows.map Grid.ofRows
private theorem box17503_11_gram270_run32_eq : (box17503_11_gram270_run24.bind (run row17503Orientation.signs 8 0x864286a18231a62142802130321061a932a8a296427682a5a285824392a172a1a671a271726142a021a0321061a972964296a285824392a1a67142a021a0a3103210)) = box17503_11_gram270_run32 := by decide +kernel

private def box17503_11_gram270_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram270_run32.bind (run row17503Orientation.signs 8 0x864286a18231a62142802130321061a932a8a296427682a5a285824392a172a1a671a271726142a021a0321061a972964296))).map Grid.toRows)
private def box17503_11_gram270_run40 : Option (Grid 11) := box17503_11_gram270_run40Rows.map Grid.ofRows
private theorem box17503_11_gram270_run40_eq : (box17503_11_gram270_run32.bind (run row17503Orientation.signs 8 0x864286a18231a62142802130321061a932a8a296427682a5a285824392a172a1a671a271726142a021a0321061a972964296)) = box17503_11_gram270_run40 := by decide +kernel

private def box17503_11_gram270_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram270_run40.bind (run row17503Orientation.signs 8 0x864286a18231a62142802130321061a932a8a296427682a5a285824392a172a1a671))).map Grid.toRows)
private def box17503_11_gram270_run48 : Option (Grid 11) := box17503_11_gram270_run48Rows.map Grid.ofRows
private theorem box17503_11_gram270_run48_eq : (box17503_11_gram270_run40.bind (run row17503Orientation.signs 8 0x864286a18231a62142802130321061a932a8a296427682a5a285824392a172a1a671)) = box17503_11_gram270_run48 := by decide +kernel

private def box17503_11_gram270_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram270_run48.bind (run row17503Orientation.signs 8 0x864286a18231a62142802130321061a932a8))).map Grid.toRows)
private def box17503_11_gram270_run56 : Option (Grid 11) := box17503_11_gram270_run56Rows.map Grid.ofRows
private theorem box17503_11_gram270_run56_eq : (box17503_11_gram270_run48.bind (run row17503Orientation.signs 8 0x864286a18231a62142802130321061a932a8)) = box17503_11_gram270_run56 := by decide +kernel

private def box17503_11_gram270_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram270_run56.bind (run row17503Orientation.signs 1 0x8642))).map Grid.toRows)
private def box17503_11_gram270_run64 : Option (Grid 11) := box17503_11_gram270_run64Rows.map Grid.ofRows
private theorem box17503_11_gram270_run64_eq : (box17503_11_gram270_run56.bind (run row17503Orientation.signs 1 0x8642)) = box17503_11_gram270_run64 := by decide +kernel

private theorem box17503_11_gram270_run : box17503_11_gram269_left.bind (run row17503Orientation.signs 65 0x864286a18231a62142802130321061a932a8a296427682a5a285824392a172a1a671a271726142a021a0321061a972964296a285824392a1a67142a021a0a310321061a9429697a174a192a1a671a041403121a0a398a69761949783718340a143919381a081a0418031403184a964a981a9748343919381a941934191a887a184a1) = box17503_11_gram270_run64 :=
  run_from_eq row17503Orientation.signs 8 57 0x864286a18231a62142802130321061a932a8a296427682a5a285824392a172a1a671a271726142a021a0321061a972964296a285824392a1a67142a021a0a310321061a9429697a174a192a1a671a041403121a0a398a69761949783718340a143919381a081a0418031403184a964a981a9748343919381a941934191a887a184a1 box17503_11_gram270_run0_eq (run_from_eq row17503Orientation.signs 8 49 0x864286a18231a62142802130321061a932a8a296427682a5a285824392a172a1a671a271726142a021a0321061a972964296a285824392a1a67142a021a0a310321061a9429697a174a192a1a671a041403121a0a398a69761949783718340a143919381a081a0418031403184a964a981a9 box17503_11_gram270_run8_eq (run_from_eq row17503Orientation.signs 8 41 0x864286a18231a62142802130321061a932a8a296427682a5a285824392a172a1a671a271726142a021a0321061a972964296a285824392a1a67142a021a0a310321061a9429697a174a192a1a671a041403121a0a398a69761949783718340a14391 box17503_11_gram270_run16_eq (run_from_eq row17503Orientation.signs 8 33 0x864286a18231a62142802130321061a932a8a296427682a5a285824392a172a1a671a271726142a021a0321061a972964296a285824392a1a67142a021a0a310321061a9429697a174a192a1a671a0414031 box17503_11_gram270_run24_eq (run_from_eq row17503Orientation.signs 8 25 0x864286a18231a62142802130321061a932a8a296427682a5a285824392a172a1a671a271726142a021a0321061a972964296a285824392a1a67142a021a0a3103210 box17503_11_gram270_run32_eq (run_from_eq row17503Orientation.signs 8 17 0x864286a18231a62142802130321061a932a8a296427682a5a285824392a172a1a671a271726142a021a0321061a972964296 box17503_11_gram270_run40_eq (run_from_eq row17503Orientation.signs 8 9 0x864286a18231a62142802130321061a932a8a296427682a5a285824392a172a1a671 box17503_11_gram270_run48_eq (run_from_eq row17503Orientation.signs 8 1 0x864286a18231a62142802130321061a932a8 box17503_11_gram270_run56_eq (box17503_11_gram270_run64_eq))))))))

def box17503_11_gram270 : Tree 11 := .close 65 0x864286a18231a62142802130321061a932a8a296427682a5a285824392a172a1a671a271726142a021a0321061a972964296a285824392a1a67142a021a0a310321061a9429697a174a192a1a671a041403121a0a398a69761949783718340a143919381a081a0418031403184a964a981a9748343919381a941934191a887a184a1
private theorem box17503_11_gram270_checked : box17503_11_gram270.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram269_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram270_run (by decide +kernel)

private def box17503_11_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram269_right.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_11_gram271_run0 : Option (Grid 11) := box17503_11_gram271_run0Rows.map Grid.ofRows
private theorem box17503_11_gram271_run0_eq : (box17503_11_gram269_right.bind (run row17503Orientation.signs 1 0xa285)) = box17503_11_gram271_run0 := by decide +kernel

private theorem box17503_11_gram271_run : box17503_11_gram269_right.bind (run row17503Orientation.signs 1 0xa285) = box17503_11_gram271_run0 :=
  box17503_11_gram271_run0_eq

private def box17503_11_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram271_run0 0 0 1 8 (175158244879040) false).map Grid.toRows)
private def box17503_11_gram271_left : Option (Grid 11) := box17503_11_gram271_leftRows.map Grid.ofRows
private theorem box17503_11_gram271_left_eq : splitChild? row17503Orientation.signs box17503_11_gram271_run0 0 0 1 8 (175158244879040) false = box17503_11_gram271_left := by decide +kernel

private def box17503_11_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram271_run0 0 0 1 8 (175158244879040) true).map Grid.toRows)
private def box17503_11_gram271_right : Option (Grid 11) := box17503_11_gram271_rightRows.map Grid.ofRows
private theorem box17503_11_gram271_right_eq : splitChild? row17503Orientation.signs box17503_11_gram271_run0 0 0 1 8 (175158244879040) true = box17503_11_gram271_right := by decide +kernel

private def box17503_11_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram271_left.bind (run row17503Orientation.signs 2 0x43818031))).map Grid.toRows)
private def box17503_11_gram272_run0 : Option (Grid 11) := box17503_11_gram272_run0Rows.map Grid.ofRows
private theorem box17503_11_gram272_run0_eq : (box17503_11_gram271_left.bind (run row17503Orientation.signs 2 0x43818031)) = box17503_11_gram272_run0 := by decide +kernel

private theorem box17503_11_gram272_run : box17503_11_gram271_left.bind (run row17503Orientation.signs 2 0x43818031) = box17503_11_gram272_run0 :=
  box17503_11_gram272_run0_eq

private def box17503_11_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram272_run0 0 0 1 10 (87089276379343) false).map Grid.toRows)
private def box17503_11_gram272_left : Option (Grid 11) := box17503_11_gram272_leftRows.map Grid.ofRows
private theorem box17503_11_gram272_left_eq : splitChild? row17503Orientation.signs box17503_11_gram272_run0 0 0 1 10 (87089276379343) false = box17503_11_gram272_left := by decide +kernel

private def box17503_11_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram272_run0 0 0 1 10 (87089276379343) true).map Grid.toRows)
private def box17503_11_gram272_right : Option (Grid 11) := box17503_11_gram272_rightRows.map Grid.ofRows
private theorem box17503_11_gram272_right_eq : splitChild? row17503Orientation.signs box17503_11_gram272_run0 0 0 1 10 (87089276379343) true = box17503_11_gram272_right := by decide +kernel

private def box17503_11_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram272_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_11_gram273_run0 : Option (Grid 11) := box17503_11_gram273_run0Rows.map Grid.ofRows
private theorem box17503_11_gram273_run0_eq : (box17503_11_gram272_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_11_gram273_run0 := by decide +kernel

private theorem box17503_11_gram273_run : box17503_11_gram272_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_11_gram273_run0 :=
  box17503_11_gram273_run0_eq

private def box17503_11_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram273_run0 0 0 8 10 (-161947168607979) false).map Grid.toRows)
private def box17503_11_gram273_left : Option (Grid 11) := box17503_11_gram273_leftRows.map Grid.ofRows
private theorem box17503_11_gram273_left_eq : splitChild? row17503Orientation.signs box17503_11_gram273_run0 0 0 8 10 (-161947168607979) false = box17503_11_gram273_left := by decide +kernel

private def box17503_11_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram273_run0 0 0 8 10 (-161947168607979) true).map Grid.toRows)
private def box17503_11_gram273_right : Option (Grid 11) := box17503_11_gram273_rightRows.map Grid.ofRows
private theorem box17503_11_gram273_right_eq : splitChild? row17503Orientation.signs box17503_11_gram273_run0 0 0 8 10 (-161947168607979) true = box17503_11_gram273_right := by decide +kernel

private def box17503_11_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram273_left.bind (run row17503Orientation.signs 8 0x7082876286428432703272a170a13281a241a041823140214280213032a87296427682a5a38592a172a1a2714031321064a953a87296a38597a174a192a14381a371a94142a021a091a87483718387a184a140a1a081))).map Grid.toRows)
private def box17503_11_gram274_run0 : Option (Grid 11) := box17503_11_gram274_run0Rows.map Grid.ofRows
private theorem box17503_11_gram274_run0_eq : (box17503_11_gram273_left.bind (run row17503Orientation.signs 8 0x7082876286428432703272a170a13281a241a041823140214280213032a87296427682a5a38592a172a1a2714031321064a953a87296a38597a174a192a14381a371a94142a021a091a87483718387a184a140a1a081)) = box17503_11_gram274_run0 := by decide +kernel

private def box17503_11_gram274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram274_run0.bind (run row17503Orientation.signs 8 0x7082876286428432703272a170a13281a241a041823140214280213032a87296427682a5a38592a172a1a2714031321064a953a87296a38597a174a192a14381a371a94142a0))).map Grid.toRows)
private def box17503_11_gram274_run8 : Option (Grid 11) := box17503_11_gram274_run8Rows.map Grid.ofRows
private theorem box17503_11_gram274_run8_eq : (box17503_11_gram274_run0.bind (run row17503Orientation.signs 8 0x7082876286428432703272a170a13281a241a041823140214280213032a87296427682a5a38592a172a1a2714031321064a953a87296a38597a174a192a14381a371a94142a0)) = box17503_11_gram274_run8 := by decide +kernel

private def box17503_11_gram274_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram274_run8.bind (run row17503Orientation.signs 8 0x7082876286428432703272a170a13281a241a041823140214280213032a87296427682a5a38592a172a1a2714031321064a953a87296))).map Grid.toRows)
private def box17503_11_gram274_run16 : Option (Grid 11) := box17503_11_gram274_run16Rows.map Grid.ofRows
private theorem box17503_11_gram274_run16_eq : (box17503_11_gram274_run8.bind (run row17503Orientation.signs 8 0x7082876286428432703272a170a13281a241a041823140214280213032a87296427682a5a38592a172a1a2714031321064a953a87296)) = box17503_11_gram274_run16 := by decide +kernel

private def box17503_11_gram274_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram274_run16.bind (run row17503Orientation.signs 8 0x7082876286428432703272a170a13281a241a041823140214280213032a87296427682a5a385))).map Grid.toRows)
private def box17503_11_gram274_run24 : Option (Grid 11) := box17503_11_gram274_run24Rows.map Grid.ofRows
private theorem box17503_11_gram274_run24_eq : (box17503_11_gram274_run16.bind (run row17503Orientation.signs 8 0x7082876286428432703272a170a13281a241a041823140214280213032a87296427682a5a385)) = box17503_11_gram274_run24 := by decide +kernel

private def box17503_11_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram274_run24.bind (run row17503Orientation.signs 8 0x7082876286428432703272a170a13281a241a0418231))).map Grid.toRows)
private def box17503_11_gram274_run32 : Option (Grid 11) := box17503_11_gram274_run32Rows.map Grid.ofRows
private theorem box17503_11_gram274_run32_eq : (box17503_11_gram274_run24.bind (run row17503Orientation.signs 8 0x7082876286428432703272a170a13281a241a0418231)) = box17503_11_gram274_run32 := by decide +kernel

private def box17503_11_gram274_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram274_run32.bind (run row17503Orientation.signs 3 0x708287628642))).map Grid.toRows)
private def box17503_11_gram274_run40 : Option (Grid 11) := box17503_11_gram274_run40Rows.map Grid.ofRows
private theorem box17503_11_gram274_run40_eq : (box17503_11_gram274_run32.bind (run row17503Orientation.signs 3 0x708287628642)) = box17503_11_gram274_run40 := by decide +kernel

private theorem box17503_11_gram274_run : box17503_11_gram273_left.bind (run row17503Orientation.signs 43 0x7082876286428432703272a170a13281a241a041823140214280213032a87296427682a5a38592a172a1a2714031321064a953a87296a38597a174a192a14381a371a94142a021a091a87483718387a184a140a1a081) = box17503_11_gram274_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x7082876286428432703272a170a13281a241a041823140214280213032a87296427682a5a38592a172a1a2714031321064a953a87296a38597a174a192a14381a371a94142a021a091a87483718387a184a140a1a081 box17503_11_gram274_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x7082876286428432703272a170a13281a241a041823140214280213032a87296427682a5a38592a172a1a2714031321064a953a87296a38597a174a192a14381a371a94142a0 box17503_11_gram274_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x7082876286428432703272a170a13281a241a041823140214280213032a87296427682a5a38592a172a1a2714031321064a953a87296 box17503_11_gram274_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x7082876286428432703272a170a13281a241a041823140214280213032a87296427682a5a385 box17503_11_gram274_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x7082876286428432703272a170a13281a241a0418231 box17503_11_gram274_run32_eq (box17503_11_gram274_run40_eq)))))

def box17503_11_gram274 : Tree 11 := .close 43 0x7082876286428432703272a170a13281a241a041823140214280213032a87296427682a5a38592a172a1a2714031321064a953a87296a38597a174a192a14381a371a94142a021a091a87483718387a184a140a1a081
private theorem box17503_11_gram274_checked : box17503_11_gram274.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram273_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram274_run (by decide +kernel)

private def box17503_11_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram273_right.bind (run row17503Orientation.signs 2 0xa94191a8))).map Grid.toRows)
private def box17503_11_gram275_run0 : Option (Grid 11) := box17503_11_gram275_run0Rows.map Grid.ofRows
private theorem box17503_11_gram275_run0_eq : (box17503_11_gram273_right.bind (run row17503Orientation.signs 2 0xa94191a8)) = box17503_11_gram275_run0 := by decide +kernel

private theorem box17503_11_gram275_run : box17503_11_gram273_right.bind (run row17503Orientation.signs 2 0xa94191a8) = box17503_11_gram275_run0 :=
  box17503_11_gram275_run0_eq

private def box17503_11_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram275_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram275_left : Option (Grid 11) := box17503_11_gram275_leftRows.map Grid.ofRows
private theorem box17503_11_gram275_left_eq : splitChild? row17503Orientation.signs box17503_11_gram275_run0 0 0 1 8 (163049309957412) false = box17503_11_gram275_left := by decide +kernel

private def box17503_11_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram275_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram275_right : Option (Grid 11) := box17503_11_gram275_rightRows.map Grid.ofRows
private theorem box17503_11_gram275_right_eq : splitChild? row17503Orientation.signs box17503_11_gram275_run0 0 0 1 8 (163049309957412) true = box17503_11_gram275_right := by decide +kernel

private def box17503_11_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram275_left.bind (run row17503Orientation.signs 8 0x321075a121a0512050a8a081a341a041403151a8718387a143818031))).map Grid.toRows)
private def box17503_11_gram276_run0 : Option (Grid 11) := box17503_11_gram276_run0Rows.map Grid.ofRows
private theorem box17503_11_gram276_run0_eq : (box17503_11_gram275_left.bind (run row17503Orientation.signs 8 0x321075a121a0512050a8a081a341a041403151a8718387a143818031)) = box17503_11_gram276_run0 := by decide +kernel

private def box17503_11_gram276_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram276_run0.bind (run row17503Orientation.signs 6 0x321075a121a0512050a8a081))).map Grid.toRows)
private def box17503_11_gram276_run8 : Option (Grid 11) := box17503_11_gram276_run8Rows.map Grid.ofRows
private theorem box17503_11_gram276_run8_eq : (box17503_11_gram276_run0.bind (run row17503Orientation.signs 6 0x321075a121a0512050a8a081)) = box17503_11_gram276_run8 := by decide +kernel

private theorem box17503_11_gram276_run : box17503_11_gram275_left.bind (run row17503Orientation.signs 14 0x321075a121a0512050a8a081a341a041403151a8718387a143818031) = box17503_11_gram276_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x321075a121a0512050a8a081a341a041403151a8718387a143818031 box17503_11_gram276_run0_eq (box17503_11_gram276_run8_eq)

private def box17503_11_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram276_run8 0 0 1 10 (80851118693623) false).map Grid.toRows)
private def box17503_11_gram276_left : Option (Grid 11) := box17503_11_gram276_leftRows.map Grid.ofRows
private theorem box17503_11_gram276_left_eq : splitChild? row17503Orientation.signs box17503_11_gram276_run8 0 0 1 10 (80851118693623) false = box17503_11_gram276_left := by decide +kernel

private def box17503_11_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram276_run8 0 0 1 10 (80851118693623) true).map Grid.toRows)
private def box17503_11_gram276_right : Option (Grid 11) := box17503_11_gram276_rightRows.map Grid.ofRows
private theorem box17503_11_gram276_right_eq : splitChild? row17503Orientation.signs box17503_11_gram276_run8 0 0 1 10 (80851118693623) true = box17503_11_gram276_right := by decide +kernel

private def box17503_11_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram276_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251218051a8823121a0))).map Grid.toRows)
private def box17503_11_gram277_run0 : Option (Grid 11) := box17503_11_gram277_run0Rows.map Grid.ofRows
private theorem box17503_11_gram277_run0_eq : (box17503_11_gram276_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251218051a8823121a0)) = box17503_11_gram277_run0 := by decide +kernel

private def box17503_11_gram277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram277_run0.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_11_gram277_run8 : Option (Grid 11) := box17503_11_gram277_run8Rows.map Grid.ofRows
private theorem box17503_11_gram277_run8_eq : (box17503_11_gram277_run0.bind (run row17503Orientation.signs 1 0x9276)) = box17503_11_gram277_run8 := by decide +kernel

private theorem box17503_11_gram277_run : box17503_11_gram276_left.bind (run row17503Orientation.signs 9 0x927697a192a172a1a251218051a8823121a0) = box17503_11_gram277_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x927697a192a172a1a251218051a8823121a0 box17503_11_gram277_run0_eq (box17503_11_gram277_run8_eq)

def box17503_11_gram277 : Tree 11 := .close 9 0x927697a192a172a1a251218051a8823121a0
private theorem box17503_11_gram277_checked : box17503_11_gram277.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram276_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram277_run (by decide +kernel)

private def box17503_11_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram276_right.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a821a77296927682a5a28597a192a1a271a2517251a941823121a0512091a851a850a87296718397a187a192a1a381a081a941))).map Grid.toRows)
private def box17503_11_gram278_run0 : Option (Grid 11) := box17503_11_gram278_run0Rows.map Grid.ofRows
private theorem box17503_11_gram278_run0_eq : (box17503_11_gram276_right.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a821a77296927682a5a28597a192a1a271a2517251a941823121a0512091a851a850a87296718397a187a192a1a381a081a941)) = box17503_11_gram278_run0 := by decide +kernel

private def box17503_11_gram278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram278_run0.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a821a77296927682a5a28597a192a1a271a2517251a941823121a0512091a851a850a8))).map Grid.toRows)
private def box17503_11_gram278_run8 : Option (Grid 11) := box17503_11_gram278_run8Rows.map Grid.ofRows
private theorem box17503_11_gram278_run8_eq : (box17503_11_gram278_run0.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a821a77296927682a5a28597a192a1a271a2517251a941823121a0512091a851a850a8)) = box17503_11_gram278_run8 := by decide +kernel

private def box17503_11_gram278_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram278_run8.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a821a77296927682a5a28597a192a1a271a251))).map Grid.toRows)
private def box17503_11_gram278_run16 : Option (Grid 11) := box17503_11_gram278_run16Rows.map Grid.ofRows
private theorem box17503_11_gram278_run16_eq : (box17503_11_gram278_run8.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a821a77296927682a5a28597a192a1a271a251)) = box17503_11_gram278_run16 := by decide +kernel

private def box17503_11_gram278_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram278_run16.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a821a7))).map Grid.toRows)
private def box17503_11_gram278_run24 : Option (Grid 11) := box17503_11_gram278_run24Rows.map Grid.ofRows
private theorem box17503_11_gram278_run24_eq : (box17503_11_gram278_run16.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a821a7)) = box17503_11_gram278_run24 := by decide +kernel

private theorem box17503_11_gram278_run : box17503_11_gram276_right.bind (run row17503Orientation.signs 32 0xa271a25121305120321021a932a821a77296927682a5a28597a192a1a271a2517251a941823121a0512091a851a850a87296718397a187a192a1a381a081a941) = box17503_11_gram278_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa271a25121305120321021a932a821a77296927682a5a28597a192a1a271a2517251a941823121a0512091a851a850a87296718397a187a192a1a381a081a941 box17503_11_gram278_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa271a25121305120321021a932a821a77296927682a5a28597a192a1a271a2517251a941823121a0512091a851a850a8 box17503_11_gram278_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa271a25121305120321021a932a821a77296927682a5a28597a192a1a271a251 box17503_11_gram278_run16_eq (box17503_11_gram278_run24_eq)))

def box17503_11_gram278 : Tree 11 := .close 32 0xa271a25121305120321021a932a821a77296927682a5a28597a192a1a271a2517251a941823121a0512091a851a850a87296718397a187a192a1a381a081a941
private theorem box17503_11_gram278_checked : box17503_11_gram278.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram276_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram278_run (by decide +kernel)

def box17503_11_gram276 : Tree 11 := .split 14 0x321075a121a0512050a8a081a341a041403151a8718387a143818031 1 10 (80851118693623) box17503_11_gram277 box17503_11_gram278
private theorem box17503_11_gram276_checked : box17503_11_gram276.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram275_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram276_run box17503_11_gram276_left_eq box17503_11_gram276_right_eq box17503_11_gram277_checked box17503_11_gram278_checked

private def box17503_11_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram275_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041403121a0512053a891a851a850a8718387a184a14381a08184318031))).map Grid.toRows)
private def box17503_11_gram279_run0 : Option (Grid 11) := box17503_11_gram279_run0Rows.map Grid.ofRows
private theorem box17503_11_gram279_run0_eq : (box17503_11_gram275_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041403121a0512053a891a851a850a8718387a184a14381a08184318031)) = box17503_11_gram279_run0 := by decide +kernel

private def box17503_11_gram279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram279_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041403121a0512053a891a851a8))).map Grid.toRows)
private def box17503_11_gram279_run8 : Option (Grid 11) := box17503_11_gram279_run8Rows.map Grid.ofRows
private theorem box17503_11_gram279_run8_eq : (box17503_11_gram279_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041403121a0512053a891a851a8)) = box17503_11_gram279_run8 := by decide +kernel

private def box17503_11_gram279_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram279_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381))).map Grid.toRows)
private def box17503_11_gram279_run16 : Option (Grid 11) := box17503_11_gram279_run16Rows.map Grid.ofRows
private theorem box17503_11_gram279_run16_eq : (box17503_11_gram279_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381)) = box17503_11_gram279_run16 := by decide +kernel

private def box17503_11_gram279_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram279_run16.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a03210))).map Grid.toRows)
private def box17503_11_gram279_run24 : Option (Grid 11) := box17503_11_gram279_run24Rows.map Grid.ofRows
private theorem box17503_11_gram279_run24_eq : (box17503_11_gram279_run16.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a03210)) = box17503_11_gram279_run24 := by decide +kernel

private def box17503_11_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram279_run24.bind (run row17503Orientation.signs 3 0x21a77296a285))).map Grid.toRows)
private def box17503_11_gram279_run32 : Option (Grid 11) := box17503_11_gram279_run32Rows.map Grid.ofRows
private theorem box17503_11_gram279_run32_eq : (box17503_11_gram279_run24.bind (run row17503Orientation.signs 3 0x21a77296a285)) = box17503_11_gram279_run32 := by decide +kernel

private theorem box17503_11_gram279_run : box17503_11_gram275_right.bind (run row17503Orientation.signs 35 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041403121a0512053a891a851a850a8718387a184a14381a08184318031) = box17503_11_gram279_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041403121a0512053a891a851a850a8718387a184a14381a08184318031 box17503_11_gram279_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041403121a0512053a891a851a8 box17503_11_gram279_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381 box17503_11_gram279_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x21a77296a285824392a142a1a271a25142a021a03210 box17503_11_gram279_run24_eq (box17503_11_gram279_run32_eq))))

def box17503_11_gram279 : Tree 11 := .close 35 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041403121a0512053a891a851a850a8718387a184a14381a08184318031
private theorem box17503_11_gram279_checked : box17503_11_gram279.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram275_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram279_run (by decide +kernel)

def box17503_11_gram275 : Tree 11 := .split 2 0xa94191a8 1 8 (163049309957412) box17503_11_gram276 box17503_11_gram279
private theorem box17503_11_gram275_checked : box17503_11_gram275.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram273_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram275_run box17503_11_gram275_left_eq box17503_11_gram275_right_eq box17503_11_gram276_checked box17503_11_gram279_checked

def box17503_11_gram273 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-161947168607979) box17503_11_gram274 box17503_11_gram275
private theorem box17503_11_gram273_checked : box17503_11_gram273.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram272_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram273_run box17503_11_gram273_left_eq box17503_11_gram273_right_eq box17503_11_gram274_checked box17503_11_gram275_checked

private def box17503_11_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram272_right.bind (run row17503Orientation.signs 8 0xa04140314381a94191a891a451a4748387a184a1))).map Grid.toRows)
private def box17503_11_gram280_run0 : Option (Grid 11) := box17503_11_gram280_run0Rows.map Grid.ofRows
private theorem box17503_11_gram280_run0_eq : (box17503_11_gram272_right.bind (run row17503Orientation.signs 8 0xa04140314381a94191a891a451a4748387a184a1)) = box17503_11_gram280_run0 := by decide +kernel

private def box17503_11_gram280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram280_run0.bind (run row17503Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box17503_11_gram280_run8 : Option (Grid 11) := box17503_11_gram280_run8Rows.map Grid.ofRows
private theorem box17503_11_gram280_run8_eq : (box17503_11_gram280_run0.bind (run row17503Orientation.signs 2 0xa0414031)) = box17503_11_gram280_run8 := by decide +kernel

private theorem box17503_11_gram280_run : box17503_11_gram272_right.bind (run row17503Orientation.signs 10 0xa04140314381a94191a891a451a4748387a184a1) = box17503_11_gram280_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa04140314381a94191a891a451a4748387a184a1 box17503_11_gram280_run0_eq (box17503_11_gram280_run8_eq)

private def box17503_11_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram280_run8 0 0 8 10 (-161947168607979) false).map Grid.toRows)
private def box17503_11_gram280_left : Option (Grid 11) := box17503_11_gram280_leftRows.map Grid.ofRows
private theorem box17503_11_gram280_left_eq : splitChild? row17503Orientation.signs box17503_11_gram280_run8 0 0 8 10 (-161947168607979) false = box17503_11_gram280_left := by decide +kernel

private def box17503_11_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram280_run8 0 0 8 10 (-161947168607979) true).map Grid.toRows)
private def box17503_11_gram280_right : Option (Grid 11) := box17503_11_gram280_rightRows.map Grid.ofRows
private theorem box17503_11_gram280_right_eq : splitChild? row17503Orientation.signs box17503_11_gram280_run8 0 0 8 10 (-161947168607979) true = box17503_11_gram280_right := by decide +kernel

private def box17503_11_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram280_left.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a95198429695a1a671a0414031321064a961a95198a69772966194954397a174a154a192a193814381a94121a064a995a875a853a891a851a8a385718387a184a1a381a081))).map Grid.toRows)
private def box17503_11_gram281_run0 : Option (Grid 11) := box17503_11_gram281_run0Rows.map Grid.ofRows
private theorem box17503_11_gram281_run0_eq : (box17503_11_gram280_left.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a95198429695a1a671a0414031321064a961a95198a69772966194954397a174a154a192a193814381a94121a064a995a875a853a891a851a8a385718387a184a1a381a081)) = box17503_11_gram281_run0 := by decide +kernel

private def box17503_11_gram281_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram281_run0.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a95198429695a1a671a0414031321064a961a95198a69772966194954397a174a154a192a193814381a94121a064a995a875a853a8))).map Grid.toRows)
private def box17503_11_gram281_run8 : Option (Grid 11) := box17503_11_gram281_run8Rows.map Grid.ofRows
private theorem box17503_11_gram281_run8_eq : (box17503_11_gram281_run0.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a95198429695a1a671a0414031321064a961a95198a69772966194954397a174a154a192a193814381a94121a064a995a875a853a8)) = box17503_11_gram281_run8 := by decide +kernel

private def box17503_11_gram281_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram281_run8.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a95198429695a1a671a0414031321064a961a95198a69772966194954397a174a154a192a1))).map Grid.toRows)
private def box17503_11_gram281_run16 : Option (Grid 11) := box17503_11_gram281_run16Rows.map Grid.ofRows
private theorem box17503_11_gram281_run16_eq : (box17503_11_gram281_run8.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a95198429695a1a671a0414031321064a961a95198a69772966194954397a174a154a192a1)) = box17503_11_gram281_run16 := by decide +kernel

private def box17503_11_gram281_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram281_run16.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a95198429695a1a671a0414031321064a961a95198))).map Grid.toRows)
private def box17503_11_gram281_run24 : Option (Grid 11) := box17503_11_gram281_run24Rows.map Grid.ofRows
private theorem box17503_11_gram281_run24_eq : (box17503_11_gram281_run16.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a95198429695a1a671a0414031321064a961a95198)) = box17503_11_gram281_run24 := by decide +kernel

private def box17503_11_gram281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram281_run24.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a951984296))).map Grid.toRows)
private def box17503_11_gram281_run32 : Option (Grid 11) := box17503_11_gram281_run32Rows.map Grid.ofRows
private theorem box17503_11_gram281_run32_eq : (box17503_11_gram281_run24.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a951984296)) = box17503_11_gram281_run32 := by decide +kernel

private def box17503_11_gram281_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram281_run32.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a271726142a021a0321061a9a2964276a2858243))).map Grid.toRows)
private def box17503_11_gram281_run40 : Option (Grid 11) := box17503_11_gram281_run40Rows.map Grid.ofRows
private theorem box17503_11_gram281_run40_eq : (box17503_11_gram281_run32.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a271726142a021a0321061a9a2964276a2858243)) = box17503_11_gram281_run40 := by decide +kernel

private def box17503_11_gram281_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram281_run40.bind (run row17503Orientation.signs 6 0x82a5a285824342a1a2717261))).map Grid.toRows)
private def box17503_11_gram281_run48 : Option (Grid 11) := box17503_11_gram281_run48Rows.map Grid.ofRows
private theorem box17503_11_gram281_run48_eq : (box17503_11_gram281_run40.bind (run row17503Orientation.signs 6 0x82a5a285824342a1a2717261)) = box17503_11_gram281_run48 := by decide +kernel

private theorem box17503_11_gram281_run : box17503_11_gram280_left.bind (run row17503Orientation.signs 54 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a95198429695a1a671a0414031321064a961a95198a69772966194954397a174a154a192a193814381a94121a064a995a875a853a891a851a8a385718387a184a1a381a081) = box17503_11_gram281_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a95198429695a1a671a0414031321064a961a95198a69772966194954397a174a154a192a193814381a94121a064a995a875a853a891a851a8a385718387a184a1a381a081 box17503_11_gram281_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a95198429695a1a671a0414031321064a961a95198a69772966194954397a174a154a192a193814381a94121a064a995a875a853a8 box17503_11_gram281_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a95198429695a1a671a0414031321064a961a95198a69772966194954397a174a154a192a1 box17503_11_gram281_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a95198429695a1a671a0414031321064a961a95198 box17503_11_gram281_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a951984296 box17503_11_gram281_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x82a5a285824342a1a271726142a021a0321061a9a2964276a2858243 box17503_11_gram281_run40_eq (box17503_11_gram281_run48_eq))))))

def box17503_11_gram281 : Tree 11 := .close 54 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a95198429695a1a671a0414031321064a961a95198a69772966194954397a174a154a192a193814381a94121a064a995a875a853a891a851a8a385718387a184a1a381a081
private theorem box17503_11_gram281_checked : box17503_11_gram281.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram280_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram281_run (by decide +kernel)

private def box17503_11_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram280_right.bind (run row17503Orientation.signs 2 0xa385a285))).map Grid.toRows)
private def box17503_11_gram282_run0 : Option (Grid 11) := box17503_11_gram282_run0Rows.map Grid.ofRows
private theorem box17503_11_gram282_run0_eq : (box17503_11_gram280_right.bind (run row17503Orientation.signs 2 0xa385a285)) = box17503_11_gram282_run0 := by decide +kernel

private theorem box17503_11_gram282_run : box17503_11_gram280_right.bind (run row17503Orientation.signs 2 0xa385a285) = box17503_11_gram282_run0 :=
  box17503_11_gram282_run0_eq

private def box17503_11_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram282_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram282_left : Option (Grid 11) := box17503_11_gram282_leftRows.map Grid.ofRows
private theorem box17503_11_gram282_left_eq : splitChild? row17503Orientation.signs box17503_11_gram282_run0 0 0 1 8 (163049309957412) false = box17503_11_gram282_left := by decide +kernel

private def box17503_11_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram282_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram282_right : Option (Grid 11) := box17503_11_gram282_rightRows.map Grid.ofRows
private theorem box17503_11_gram282_right_eq : splitChild? row17503Orientation.signs box17503_11_gram282_run0 0 0 1 8 (163049309957412) true = box17503_11_gram282_right := by decide +kernel

private def box17503_11_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram282_left.bind (run row17503Orientation.signs 8 0x429692769243725142802130321032a85198427682a5954375a154a1a27121a053a851987296954354a192a172a1a341a041403142a021a053a8519864a7954397a174a154a14381a341a041403153a851a8718387a184a1a38193814381a08140818031))).map Grid.toRows)
private def box17503_11_gram283_run0 : Option (Grid 11) := box17503_11_gram283_run0Rows.map Grid.ofRows
private theorem box17503_11_gram283_run0_eq : (box17503_11_gram282_left.bind (run row17503Orientation.signs 8 0x429692769243725142802130321032a85198427682a5954375a154a1a27121a053a851987296954354a192a172a1a341a041403142a021a053a8519864a7954397a174a154a14381a341a041403153a851a8718387a184a1a38193814381a08140818031)) = box17503_11_gram283_run0 := by decide +kernel

private def box17503_11_gram283_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram283_run0.bind (run row17503Orientation.signs 8 0x429692769243725142802130321032a85198427682a5954375a154a1a27121a053a851987296954354a192a172a1a341a041403142a021a053a8519864a7954397a174a154a14381a341a041403153a851a87183))).map Grid.toRows)
private def box17503_11_gram283_run8 : Option (Grid 11) := box17503_11_gram283_run8Rows.map Grid.ofRows
private theorem box17503_11_gram283_run8_eq : (box17503_11_gram283_run0.bind (run row17503Orientation.signs 8 0x429692769243725142802130321032a85198427682a5954375a154a1a27121a053a851987296954354a192a172a1a341a041403142a021a053a8519864a7954397a174a154a14381a341a041403153a851a87183)) = box17503_11_gram283_run8 := by decide +kernel

private def box17503_11_gram283_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram283_run8.bind (run row17503Orientation.signs 8 0x429692769243725142802130321032a85198427682a5954375a154a1a27121a053a851987296954354a192a172a1a341a041403142a021a053a8519864a7954397a174a1))).map Grid.toRows)
private def box17503_11_gram283_run16 : Option (Grid 11) := box17503_11_gram283_run16Rows.map Grid.ofRows
private theorem box17503_11_gram283_run16_eq : (box17503_11_gram283_run8.bind (run row17503Orientation.signs 8 0x429692769243725142802130321032a85198427682a5954375a154a1a27121a053a851987296954354a192a172a1a341a041403142a021a053a8519864a7954397a174a1)) = box17503_11_gram283_run16 := by decide +kernel

private def box17503_11_gram283_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram283_run16.bind (run row17503Orientation.signs 8 0x429692769243725142802130321032a85198427682a5954375a154a1a27121a053a851987296954354a192a172a1a341a0414031))).map Grid.toRows)
private def box17503_11_gram283_run24 : Option (Grid 11) := box17503_11_gram283_run24Rows.map Grid.ofRows
private theorem box17503_11_gram283_run24_eq : (box17503_11_gram283_run16.bind (run row17503Orientation.signs 8 0x429692769243725142802130321032a85198427682a5954375a154a1a27121a053a851987296954354a192a172a1a341a0414031)) = box17503_11_gram283_run24 := by decide +kernel

private def box17503_11_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram283_run24.bind (run row17503Orientation.signs 8 0x429692769243725142802130321032a85198427682a5954375a154a1a27121a053a85198))).map Grid.toRows)
private def box17503_11_gram283_run32 : Option (Grid 11) := box17503_11_gram283_run32Rows.map Grid.ofRows
private theorem box17503_11_gram283_run32_eq : (box17503_11_gram283_run24.bind (run row17503Orientation.signs 8 0x429692769243725142802130321032a85198427682a5954375a154a1a27121a053a85198)) = box17503_11_gram283_run32 := by decide +kernel

private def box17503_11_gram283_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram283_run32.bind (run row17503Orientation.signs 8 0x429692769243725142802130321032a851984276))).map Grid.toRows)
private def box17503_11_gram283_run40 : Option (Grid 11) := box17503_11_gram283_run40Rows.map Grid.ofRows
private theorem box17503_11_gram283_run40_eq : (box17503_11_gram283_run32.bind (run row17503Orientation.signs 8 0x429692769243725142802130321032a851984276)) = box17503_11_gram283_run40 := by decide +kernel

private def box17503_11_gram283_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram283_run40.bind (run row17503Orientation.signs 2 0x42969276))).map Grid.toRows)
private def box17503_11_gram283_run48 : Option (Grid 11) := box17503_11_gram283_run48Rows.map Grid.ofRows
private theorem box17503_11_gram283_run48_eq : (box17503_11_gram283_run40.bind (run row17503Orientation.signs 2 0x42969276)) = box17503_11_gram283_run48 := by decide +kernel

private theorem box17503_11_gram283_run : box17503_11_gram282_left.bind (run row17503Orientation.signs 50 0x429692769243725142802130321032a85198427682a5954375a154a1a27121a053a851987296954354a192a172a1a341a041403142a021a053a8519864a7954397a174a154a14381a341a041403153a851a8718387a184a1a38193814381a08140818031) = box17503_11_gram283_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x429692769243725142802130321032a85198427682a5954375a154a1a27121a053a851987296954354a192a172a1a341a041403142a021a053a8519864a7954397a174a154a14381a341a041403153a851a8718387a184a1a38193814381a08140818031 box17503_11_gram283_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x429692769243725142802130321032a85198427682a5954375a154a1a27121a053a851987296954354a192a172a1a341a041403142a021a053a8519864a7954397a174a154a14381a341a041403153a851a87183 box17503_11_gram283_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x429692769243725142802130321032a85198427682a5954375a154a1a27121a053a851987296954354a192a172a1a341a041403142a021a053a8519864a7954397a174a1 box17503_11_gram283_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x429692769243725142802130321032a85198427682a5954375a154a1a27121a053a851987296954354a192a172a1a341a0414031 box17503_11_gram283_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x429692769243725142802130321032a85198427682a5954375a154a1a27121a053a85198 box17503_11_gram283_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x429692769243725142802130321032a851984276 box17503_11_gram283_run40_eq (box17503_11_gram283_run48_eq))))))

def box17503_11_gram283 : Tree 11 := .close 50 0x429692769243725142802130321032a85198427682a5954375a154a1a27121a053a851987296954354a192a172a1a341a041403142a021a053a8519864a7954397a174a154a14381a341a041403153a851a8718387a184a1a38193814381a08140818031
private theorem box17503_11_gram283_checked : box17503_11_gram283.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram282_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram283_run (by decide +kernel)

private def box17503_11_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram282_right.bind (run row17503Orientation.signs 8 0xa852a271a25182312130321032a85198729682a5a285a3849543824397a154a192a142a19381438142a021a0a210421053a891a851a8718387a184a140a1a381a08184318031))).map Grid.toRows)
private def box17503_11_gram284_run0 : Option (Grid 11) := box17503_11_gram284_run0Rows.map Grid.ofRows
private theorem box17503_11_gram284_run0_eq : (box17503_11_gram282_right.bind (run row17503Orientation.signs 8 0xa852a271a25182312130321032a85198729682a5a285a3849543824397a154a192a142a19381438142a021a0a210421053a891a851a8718387a184a140a1a381a08184318031)) = box17503_11_gram284_run0 := by decide +kernel

private def box17503_11_gram284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram284_run0.bind (run row17503Orientation.signs 8 0xa852a271a25182312130321032a85198729682a5a285a3849543824397a154a192a142a19381438142a021a0a210421053a891a851a8))).map Grid.toRows)
private def box17503_11_gram284_run8 : Option (Grid 11) := box17503_11_gram284_run8Rows.map Grid.ofRows
private theorem box17503_11_gram284_run8_eq : (box17503_11_gram284_run0.bind (run row17503Orientation.signs 8 0xa852a271a25182312130321032a85198729682a5a285a3849543824397a154a192a142a19381438142a021a0a210421053a891a851a8)) = box17503_11_gram284_run8 := by decide +kernel

private def box17503_11_gram284_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram284_run8.bind (run row17503Orientation.signs 8 0xa852a271a25182312130321032a85198729682a5a285a3849543824397a154a192a142a19381))).map Grid.toRows)
private def box17503_11_gram284_run16 : Option (Grid 11) := box17503_11_gram284_run16Rows.map Grid.ofRows
private theorem box17503_11_gram284_run16_eq : (box17503_11_gram284_run8.bind (run row17503Orientation.signs 8 0xa852a271a25182312130321032a85198729682a5a285a3849543824397a154a192a142a19381)) = box17503_11_gram284_run16 := by decide +kernel

private def box17503_11_gram284_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram284_run16.bind (run row17503Orientation.signs 8 0xa852a271a25182312130321032a85198729682a5a285))).map Grid.toRows)
private def box17503_11_gram284_run24 : Option (Grid 11) := box17503_11_gram284_run24Rows.map Grid.ofRows
private theorem box17503_11_gram284_run24_eq : (box17503_11_gram284_run16.bind (run row17503Orientation.signs 8 0xa852a271a25182312130321032a85198729682a5a285)) = box17503_11_gram284_run24 := by decide +kernel

private def box17503_11_gram284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram284_run24.bind (run row17503Orientation.signs 3 0xa852a271a251))).map Grid.toRows)
private def box17503_11_gram284_run32 : Option (Grid 11) := box17503_11_gram284_run32Rows.map Grid.ofRows
private theorem box17503_11_gram284_run32_eq : (box17503_11_gram284_run24.bind (run row17503Orientation.signs 3 0xa852a271a251)) = box17503_11_gram284_run32 := by decide +kernel

private theorem box17503_11_gram284_run : box17503_11_gram282_right.bind (run row17503Orientation.signs 35 0xa852a271a25182312130321032a85198729682a5a285a3849543824397a154a192a142a19381438142a021a0a210421053a891a851a8718387a184a140a1a381a08184318031) = box17503_11_gram284_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa852a271a25182312130321032a85198729682a5a285a3849543824397a154a192a142a19381438142a021a0a210421053a891a851a8718387a184a140a1a381a08184318031 box17503_11_gram284_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa852a271a25182312130321032a85198729682a5a285a3849543824397a154a192a142a19381438142a021a0a210421053a891a851a8 box17503_11_gram284_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa852a271a25182312130321032a85198729682a5a285a3849543824397a154a192a142a19381 box17503_11_gram284_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa852a271a25182312130321032a85198729682a5a285 box17503_11_gram284_run24_eq (box17503_11_gram284_run32_eq))))

def box17503_11_gram284 : Tree 11 := .close 35 0xa852a271a25182312130321032a85198729682a5a285a3849543824397a154a192a142a19381438142a021a0a210421053a891a851a8718387a184a140a1a381a08184318031
private theorem box17503_11_gram284_checked : box17503_11_gram284.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram282_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram284_run (by decide +kernel)

def box17503_11_gram282 : Tree 11 := .split 2 0xa385a285 1 8 (163049309957412) box17503_11_gram283 box17503_11_gram284
private theorem box17503_11_gram282_checked : box17503_11_gram282.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram280_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram282_run box17503_11_gram282_left_eq box17503_11_gram282_right_eq box17503_11_gram283_checked box17503_11_gram284_checked

def box17503_11_gram280 : Tree 11 := .split 10 0xa04140314381a94191a891a451a4748387a184a1 8 10 (-161947168607979) box17503_11_gram281 box17503_11_gram282
private theorem box17503_11_gram280_checked : box17503_11_gram280.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram272_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram280_run box17503_11_gram280_left_eq box17503_11_gram280_right_eq box17503_11_gram281_checked box17503_11_gram282_checked

def box17503_11_gram272 : Tree 11 := .split 2 0x43818031 1 10 (87089276379343) box17503_11_gram273 box17503_11_gram280
private theorem box17503_11_gram272_checked : box17503_11_gram272.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram271_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram272_run box17503_11_gram272_left_eq box17503_11_gram272_right_eq box17503_11_gram273_checked box17503_11_gram280_checked

private def box17503_11_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram271_right.bind (run row17503Orientation.signs 8 0x21766194643272a142a12130a28532848243637272a17296427682a5a285328492a172a1823142802130321072964296a2853284824392a142802130429682a5a2853284924382434280429682a5a285824392a142a142a032104296a28592a1823121a03210a084403121a064a982a5a08497a174a193814381a9414031a21091a8748387a184a14381a08184318031))).map Grid.toRows)
private def box17503_11_gram285_run0 : Option (Grid 11) := box17503_11_gram285_run0Rows.map Grid.ofRows
private theorem box17503_11_gram285_run0_eq : (box17503_11_gram271_right.bind (run row17503Orientation.signs 8 0x21766194643272a142a12130a28532848243637272a17296427682a5a285328492a172a1823142802130321072964296a2853284824392a142802130429682a5a2853284924382434280429682a5a285824392a142a142a032104296a28592a1823121a03210a084403121a064a982a5a08497a174a193814381a9414031a21091a8748387a184a14381a08184318031)) = box17503_11_gram285_run0 := by decide +kernel

private def box17503_11_gram285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram285_run0.bind (run row17503Orientation.signs 8 0x21766194643272a142a12130a28532848243637272a17296427682a5a285328492a172a1823142802130321072964296a2853284824392a142802130429682a5a2853284924382434280429682a5a285824392a142a142a032104296a28592a1823121a03210a084403121a064a982a5a08497a174a193814381a9414031a210))).map Grid.toRows)
private def box17503_11_gram285_run8 : Option (Grid 11) := box17503_11_gram285_run8Rows.map Grid.ofRows
private theorem box17503_11_gram285_run8_eq : (box17503_11_gram285_run0.bind (run row17503Orientation.signs 8 0x21766194643272a142a12130a28532848243637272a17296427682a5a285328492a172a1823142802130321072964296a2853284824392a142802130429682a5a2853284924382434280429682a5a285824392a142a142a032104296a28592a1823121a03210a084403121a064a982a5a08497a174a193814381a9414031a210)) = box17503_11_gram285_run8 := by decide +kernel

private def box17503_11_gram285_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram285_run8.bind (run row17503Orientation.signs 8 0x21766194643272a142a12130a28532848243637272a17296427682a5a285328492a172a1823142802130321072964296a2853284824392a142802130429682a5a2853284924382434280429682a5a285824392a142a142a032104296a28592a1823121a03210a084403121a064a982a5))).map Grid.toRows)
private def box17503_11_gram285_run16 : Option (Grid 11) := box17503_11_gram285_run16Rows.map Grid.ofRows
private theorem box17503_11_gram285_run16_eq : (box17503_11_gram285_run8.bind (run row17503Orientation.signs 8 0x21766194643272a142a12130a28532848243637272a17296427682a5a285328492a172a1823142802130321072964296a2853284824392a142802130429682a5a2853284924382434280429682a5a285824392a142a142a032104296a28592a1823121a03210a084403121a064a982a5)) = box17503_11_gram285_run16 := by decide +kernel

private def box17503_11_gram285_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram285_run16.bind (run row17503Orientation.signs 8 0x21766194643272a142a12130a28532848243637272a17296427682a5a285328492a172a1823142802130321072964296a2853284824392a142802130429682a5a2853284924382434280429682a5a285824392a142a142a032104296a28592a1))).map Grid.toRows)
private def box17503_11_gram285_run24 : Option (Grid 11) := box17503_11_gram285_run24Rows.map Grid.ofRows
private theorem box17503_11_gram285_run24_eq : (box17503_11_gram285_run16.bind (run row17503Orientation.signs 8 0x21766194643272a142a12130a28532848243637272a17296427682a5a285328492a172a1823142802130321072964296a2853284824392a142802130429682a5a2853284924382434280429682a5a285824392a142a142a032104296a28592a1)) = box17503_11_gram285_run24 := by decide +kernel

private def box17503_11_gram285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram285_run24.bind (run row17503Orientation.signs 8 0x21766194643272a142a12130a28532848243637272a17296427682a5a285328492a172a1823142802130321072964296a2853284824392a142802130429682a5a2853284924382434280429682a5a285))).map Grid.toRows)
private def box17503_11_gram285_run32 : Option (Grid 11) := box17503_11_gram285_run32Rows.map Grid.ofRows
private theorem box17503_11_gram285_run32_eq : (box17503_11_gram285_run24.bind (run row17503Orientation.signs 8 0x21766194643272a142a12130a28532848243637272a17296427682a5a285328492a172a1823142802130321072964296a2853284824392a142802130429682a5a2853284924382434280429682a5a285)) = box17503_11_gram285_run32 := by decide +kernel

private def box17503_11_gram285_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram285_run32.bind (run row17503Orientation.signs 8 0x21766194643272a142a12130a28532848243637272a17296427682a5a285328492a172a1823142802130321072964296a2853284824392a142802130429682a5))).map Grid.toRows)
private def box17503_11_gram285_run40 : Option (Grid 11) := box17503_11_gram285_run40Rows.map Grid.ofRows
private theorem box17503_11_gram285_run40_eq : (box17503_11_gram285_run32.bind (run row17503Orientation.signs 8 0x21766194643272a142a12130a28532848243637272a17296427682a5a285328492a172a1823142802130321072964296a2853284824392a142802130429682a5)) = box17503_11_gram285_run40 := by decide +kernel

private def box17503_11_gram285_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram285_run40.bind (run row17503Orientation.signs 8 0x21766194643272a142a12130a28532848243637272a17296427682a5a285328492a172a1823142802130321072964296))).map Grid.toRows)
private def box17503_11_gram285_run48 : Option (Grid 11) := box17503_11_gram285_run48Rows.map Grid.ofRows
private theorem box17503_11_gram285_run48_eq : (box17503_11_gram285_run40.bind (run row17503Orientation.signs 8 0x21766194643272a142a12130a28532848243637272a17296427682a5a285328492a172a1823142802130321072964296)) = box17503_11_gram285_run48 := by decide +kernel

private def box17503_11_gram285_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram285_run48.bind (run row17503Orientation.signs 8 0x21766194643272a142a12130a28532848243637272a17296427682a5a2853284))).map Grid.toRows)
private def box17503_11_gram285_run56 : Option (Grid 11) := box17503_11_gram285_run56Rows.map Grid.ofRows
private theorem box17503_11_gram285_run56_eq : (box17503_11_gram285_run48.bind (run row17503Orientation.signs 8 0x21766194643272a142a12130a28532848243637272a17296427682a5a2853284)) = box17503_11_gram285_run56 := by decide +kernel

private def box17503_11_gram285_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram285_run56.bind (run row17503Orientation.signs 8 0x21766194643272a142a12130a2853284))).map Grid.toRows)
private def box17503_11_gram285_run64 : Option (Grid 11) := box17503_11_gram285_run64Rows.map Grid.ofRows
private theorem box17503_11_gram285_run64_eq : (box17503_11_gram285_run56.bind (run row17503Orientation.signs 8 0x21766194643272a142a12130a2853284)) = box17503_11_gram285_run64 := by decide +kernel

private theorem box17503_11_gram285_run : box17503_11_gram271_right.bind (run row17503Orientation.signs 72 0x21766194643272a142a12130a28532848243637272a17296427682a5a285328492a172a1823142802130321072964296a2853284824392a142802130429682a5a2853284924382434280429682a5a285824392a142a142a032104296a28592a1823121a03210a084403121a064a982a5a08497a174a193814381a9414031a21091a8748387a184a14381a08184318031) = box17503_11_gram285_run64 :=
  run_from_eq row17503Orientation.signs 8 64 0x21766194643272a142a12130a28532848243637272a17296427682a5a285328492a172a1823142802130321072964296a2853284824392a142802130429682a5a2853284924382434280429682a5a285824392a142a142a032104296a28592a1823121a03210a084403121a064a982a5a08497a174a193814381a9414031a21091a8748387a184a14381a08184318031 box17503_11_gram285_run0_eq (run_from_eq row17503Orientation.signs 8 56 0x21766194643272a142a12130a28532848243637272a17296427682a5a285328492a172a1823142802130321072964296a2853284824392a142802130429682a5a2853284924382434280429682a5a285824392a142a142a032104296a28592a1823121a03210a084403121a064a982a5a08497a174a193814381a9414031a210 box17503_11_gram285_run8_eq (run_from_eq row17503Orientation.signs 8 48 0x21766194643272a142a12130a28532848243637272a17296427682a5a285328492a172a1823142802130321072964296a2853284824392a142802130429682a5a2853284924382434280429682a5a285824392a142a142a032104296a28592a1823121a03210a084403121a064a982a5 box17503_11_gram285_run16_eq (run_from_eq row17503Orientation.signs 8 40 0x21766194643272a142a12130a28532848243637272a17296427682a5a285328492a172a1823142802130321072964296a2853284824392a142802130429682a5a2853284924382434280429682a5a285824392a142a142a032104296a28592a1 box17503_11_gram285_run24_eq (run_from_eq row17503Orientation.signs 8 32 0x21766194643272a142a12130a28532848243637272a17296427682a5a285328492a172a1823142802130321072964296a2853284824392a142802130429682a5a2853284924382434280429682a5a285 box17503_11_gram285_run32_eq (run_from_eq row17503Orientation.signs 8 24 0x21766194643272a142a12130a28532848243637272a17296427682a5a285328492a172a1823142802130321072964296a2853284824392a142802130429682a5 box17503_11_gram285_run40_eq (run_from_eq row17503Orientation.signs 8 16 0x21766194643272a142a12130a28532848243637272a17296427682a5a285328492a172a1823142802130321072964296 box17503_11_gram285_run48_eq (run_from_eq row17503Orientation.signs 8 8 0x21766194643272a142a12130a28532848243637272a17296427682a5a2853284 box17503_11_gram285_run56_eq (box17503_11_gram285_run64_eq))))))))

def box17503_11_gram285 : Tree 11 := .close 72 0x21766194643272a142a12130a28532848243637272a17296427682a5a285328492a172a1823142802130321072964296a2853284824392a142802130429682a5a2853284924382434280429682a5a285824392a142a142a032104296a28592a1823121a03210a084403121a064a982a5a08497a174a193814381a9414031a21091a8748387a184a14381a08184318031
private theorem box17503_11_gram285_checked : box17503_11_gram285.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram271_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram285_run (by decide +kernel)

def box17503_11_gram271 : Tree 11 := .split 1 0xa285 1 8 (175158244879040) box17503_11_gram272 box17503_11_gram285
private theorem box17503_11_gram271_checked : box17503_11_gram271.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram269_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram271_run box17503_11_gram271_left_eq box17503_11_gram271_right_eq box17503_11_gram272_checked box17503_11_gram285_checked

def box17503_11_gram269 : Tree 11 := .split 1 0x84a1 8 10 (-174423483979418) box17503_11_gram270 box17503_11_gram271
private theorem box17503_11_gram269_checked : box17503_11_gram269.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram243_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram269_run box17503_11_gram269_left_eq box17503_11_gram269_right_eq box17503_11_gram270_checked box17503_11_gram271_checked

def box17503_11_gram243 : Tree 11 := .split 1 0x8431 1 10 (74612961007904) box17503_11_gram244 box17503_11_gram269
theorem box17503_11_gram243_checked : box17503_11_gram243.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram159_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram243_run box17503_11_gram243_left_eq box17503_11_gram243_right_eq box17503_11_gram244_checked box17503_11_gram269_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
