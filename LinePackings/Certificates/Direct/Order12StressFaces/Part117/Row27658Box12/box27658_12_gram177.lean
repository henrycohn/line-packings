module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.Bounds

/-! # Gram checks for row 27658 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_12_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram176_left.bind (run row27658Orientation.signs 10 0x9540854142314031547143715071327021707310))).map Grid.toRows)
private def box27658_12_gram177_run0 : Option (Grid 12) := box27658_12_gram177_run0Rows.map Grid.ofRows
private theorem box27658_12_gram177_run0_eq : (box27658_12_gram176_left.bind (run row27658Orientation.signs 10 0x9540854142314031547143715071327021707310)) = box27658_12_gram177_run0 := by decide +kernel

private theorem box27658_12_gram177_run : box27658_12_gram176_left.bind (run row27658Orientation.signs 10 0x9540854142314031547143715071327021707310) = box27658_12_gram177_run0 :=
  box27658_12_gram177_run0_eq

private def box27658_12_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram177_run0 0 0 0 7 (119092227965824) false).map Grid.toRows)
private def box27658_12_gram177_left : Option (Grid 12) := box27658_12_gram177_leftRows.map Grid.ofRows
private theorem box27658_12_gram177_left_eq : splitChild? row27658Orientation.signs box27658_12_gram177_run0 0 0 0 7 (119092227965824) false = box27658_12_gram177_left := by decide +kernel

private def box27658_12_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram177_run0 0 0 0 7 (119092227965824) true).map Grid.toRows)
private def box27658_12_gram177_right : Option (Grid 12) := box27658_12_gram177_rightRows.map Grid.ofRows
private theorem box27658_12_gram177_right_eq : splitChild? row27658Orientation.signs box27658_12_gram177_run0 0 0 0 7 (119092227965824) true = box27658_12_gram177_right := by decide +kernel

private def box27658_12_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram177_left.bind (run row27658Orientation.signs 6 0x954090535341403143717310))).map Grid.toRows)
private def box27658_12_gram178_run0 : Option (Grid 12) := box27658_12_gram178_run0Rows.map Grid.ofRows
private theorem box27658_12_gram178_run0_eq : (box27658_12_gram177_left.bind (run row27658Orientation.signs 6 0x954090535341403143717310)) = box27658_12_gram178_run0 := by decide +kernel

private theorem box27658_12_gram178_run : box27658_12_gram177_left.bind (run row27658Orientation.signs 6 0x954090535341403143717310) = box27658_12_gram178_run0 :=
  box27658_12_gram178_run0_eq

private def box27658_12_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram178_run0 0 0 1 7 (-83799119439977) false).map Grid.toRows)
private def box27658_12_gram178_left : Option (Grid 12) := box27658_12_gram178_leftRows.map Grid.ofRows
private theorem box27658_12_gram178_left_eq : splitChild? row27658Orientation.signs box27658_12_gram178_run0 0 0 1 7 (-83799119439977) false = box27658_12_gram178_left := by decide +kernel

private def box27658_12_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram178_run0 0 0 1 7 (-83799119439977) true).map Grid.toRows)
private def box27658_12_gram178_right : Option (Grid 12) := box27658_12_gram178_rightRows.map Grid.ofRows
private theorem box27658_12_gram178_right_eq : splitChild? row27658Orientation.signs box27658_12_gram178_run0 0 0 1 7 (-83799119439977) true = box27658_12_gram178_right := by decide +kernel

private def box27658_12_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram178_left.bind (run row27658Orientation.signs 32 0x81b6b176b6a5b69586756175b593b1936532b781b7409540914065bab695b593b193b083657352739053867153415041403186219540b384b1848673617390539143763285718471547153714371827150714071327021707310))).map Grid.toRows)
private def box27658_12_gram179_run0 : Option (Grid 12) := box27658_12_gram179_run0Rows.map Grid.ofRows
private theorem box27658_12_gram179_run0_eq : (box27658_12_gram178_left.bind (run row27658Orientation.signs 32 0x81b6b176b6a5b69586756175b593b1936532b781b7409540914065bab695b593b193b083657352739053867153415041403186219540b384b1848673617390539143763285718471547153714371827150714071327021707310)) = box27658_12_gram179_run0 := by decide +kernel

private def box27658_12_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram179_run0.bind (run row27658Orientation.signs 13 0x81b6b176b6a5b69586756175b593b1936532b781b74095409140))).map Grid.toRows)
private def box27658_12_gram179_run32 : Option (Grid 12) := box27658_12_gram179_run32Rows.map Grid.ofRows
private theorem box27658_12_gram179_run32_eq : (box27658_12_gram179_run0.bind (run row27658Orientation.signs 13 0x81b6b176b6a5b69586756175b593b1936532b781b74095409140)) = box27658_12_gram179_run32 := by decide +kernel

private theorem box27658_12_gram179_run : box27658_12_gram178_left.bind (run row27658Orientation.signs 45 0x81b6b176b6a5b69586756175b593b1936532b781b7409540914065bab695b593b193b083657352739053867153415041403186219540b384b1848673617390539143763285718471547153714371827150714071327021707310) = box27658_12_gram179_run32 :=
  run_from_eq row27658Orientation.signs 32 13 0x81b6b176b6a5b69586756175b593b1936532b781b7409540914065bab695b593b193b083657352739053867153415041403186219540b384b1848673617390539143763285718471547153714371827150714071327021707310 box27658_12_gram179_run0_eq (box27658_12_gram179_run32_eq)

def box27658_12_gram179 : Tree 12 := .close 45 0x81b6b176b6a5b69586756175b593b1936532b781b7409540914065bab695b593b193b083657352739053867153415041403186219540b384b1848673617390539143763285718471547153714371827150714071327021707310
private theorem box27658_12_gram179_checked : box27658_12_gram179.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram178_left = true :=
  Tree.checkToFrom_close_eq box27658_12_gram179_run (by decide +kernel)

private def box27658_12_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram178_right.bind (run row27658Orientation.signs 25 0xb593b781954065bab695b593b193905365325031b740954091409174b08390535341403197409540b3849053547143715071))).map Grid.toRows)
private def box27658_12_gram180_run0 : Option (Grid 12) := box27658_12_gram180_run0Rows.map Grid.ofRows
private theorem box27658_12_gram180_run0_eq : (box27658_12_gram178_right.bind (run row27658Orientation.signs 25 0xb593b781954065bab695b593b193905365325031b740954091409174b08390535341403197409540b3849053547143715071)) = box27658_12_gram180_run0 := by decide +kernel

private theorem box27658_12_gram180_run : box27658_12_gram178_right.bind (run row27658Orientation.signs 25 0xb593b781954065bab695b593b193905365325031b740954091409174b08390535341403197409540b3849053547143715071) = box27658_12_gram180_run0 :=
  box27658_12_gram180_run0_eq

private def box27658_12_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram180_run0 0 0 0 7 (116405606269138) false).map Grid.toRows)
private def box27658_12_gram180_left : Option (Grid 12) := box27658_12_gram180_leftRows.map Grid.ofRows
private theorem box27658_12_gram180_left_eq : splitChild? row27658Orientation.signs box27658_12_gram180_run0 0 0 0 7 (116405606269138) false = box27658_12_gram180_left := by decide +kernel

private def box27658_12_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram180_run0 0 0 0 7 (116405606269138) true).map Grid.toRows)
private def box27658_12_gram180_right : Option (Grid 12) := box27658_12_gram180_rightRows.map Grid.ofRows
private theorem box27658_12_gram180_right_eq : splitChild? row27658Orientation.signs box27658_12_gram180_run0 0 0 0 7 (116405606269138) true = box27658_12_gram180_right := by decide +kernel

private def box27658_12_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram180_left.bind (run row27658Orientation.signs 31 0x21b8b176b6a5b2a56175a265653282715271217065ba6197b296b6952174b593b193653253419270427097409540b3845074527376324371407132707310))).map Grid.toRows)
private def box27658_12_gram181_run0 : Option (Grid 12) := box27658_12_gram181_run0Rows.map Grid.ofRows
private theorem box27658_12_gram181_run0_eq : (box27658_12_gram180_left.bind (run row27658Orientation.signs 31 0x21b8b176b6a5b2a56175a265653282715271217065ba6197b296b6952174b593b193653253419270427097409540b3845074527376324371407132707310)) = box27658_12_gram181_run0 := by decide +kernel

private theorem box27658_12_gram181_run : box27658_12_gram180_left.bind (run row27658Orientation.signs 31 0x21b8b176b6a5b2a56175a265653282715271217065ba6197b296b6952174b593b193653253419270427097409540b3845074527376324371407132707310) = box27658_12_gram181_run0 :=
  box27658_12_gram181_run0_eq

def box27658_12_gram181 : Tree 12 := .close 31 0x21b8b176b6a5b2a56175a265653282715271217065ba6197b296b6952174b593b193653253419270427097409540b3845074527376324371407132707310
private theorem box27658_12_gram181_checked : box27658_12_gram181.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram180_left = true :=
  Tree.checkToFrom_close_eq box27658_12_gram181_run (by decide +kernel)

private def box27658_12_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram180_right.bind (run row27658Orientation.signs 32 0x86b18671b176b6a56175b593b19365326132954065bab5a6b6a5b695617591742174b5935273905365325341403142709740954065bab695b38486736573527390537632437150714071327021707310))).map Grid.toRows)
private def box27658_12_gram182_run0 : Option (Grid 12) := box27658_12_gram182_run0Rows.map Grid.ofRows
private theorem box27658_12_gram182_run0_eq : (box27658_12_gram180_right.bind (run row27658Orientation.signs 32 0x86b18671b176b6a56175b593b19365326132954065bab5a6b6a5b695617591742174b5935273905365325341403142709740954065bab695b38486736573527390537632437150714071327021707310)) = box27658_12_gram182_run0 := by decide +kernel

private def box27658_12_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram182_run0.bind (run row27658Orientation.signs 8 0x86b18671b176b6a56175b593b1936532))).map Grid.toRows)
private def box27658_12_gram182_run32 : Option (Grid 12) := box27658_12_gram182_run32Rows.map Grid.ofRows
private theorem box27658_12_gram182_run32_eq : (box27658_12_gram182_run0.bind (run row27658Orientation.signs 8 0x86b18671b176b6a56175b593b1936532)) = box27658_12_gram182_run32 := by decide +kernel

private theorem box27658_12_gram182_run : box27658_12_gram180_right.bind (run row27658Orientation.signs 40 0x86b18671b176b6a56175b593b19365326132954065bab5a6b6a5b695617591742174b5935273905365325341403142709740954065bab695b38486736573527390537632437150714071327021707310) = box27658_12_gram182_run32 :=
  run_from_eq row27658Orientation.signs 32 8 0x86b18671b176b6a56175b593b19365326132954065bab5a6b6a5b695617591742174b5935273905365325341403142709740954065bab695b38486736573527390537632437150714071327021707310 box27658_12_gram182_run0_eq (box27658_12_gram182_run32_eq)

def box27658_12_gram182 : Tree 12 := .close 40 0x86b18671b176b6a56175b593b19365326132954065bab5a6b6a5b695617591742174b5935273905365325341403142709740954065bab695b38486736573527390537632437150714071327021707310
private theorem box27658_12_gram182_checked : box27658_12_gram182.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram180_right = true :=
  Tree.checkToFrom_close_eq box27658_12_gram182_run (by decide +kernel)

def box27658_12_gram180 : Tree 12 := .split 25 0xb593b781954065bab695b593b193905365325031b740954091409174b08390535341403197409540b3849053547143715071 0 7 (116405606269138) box27658_12_gram181 box27658_12_gram182
private theorem box27658_12_gram180_checked : box27658_12_gram180.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram178_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram180_run box27658_12_gram180_left_eq box27658_12_gram180_right_eq box27658_12_gram181_checked box27658_12_gram182_checked

def box27658_12_gram178 : Tree 12 := .split 6 0x954090535341403143717310 1 7 (-83799119439977) box27658_12_gram179 box27658_12_gram180
private theorem box27658_12_gram178_checked : box27658_12_gram178.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram177_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram178_run box27658_12_gram178_left_eq box27658_12_gram178_right_eq box27658_12_gram179_checked box27658_12_gram180_checked

private def box27658_12_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram177_right.bind (run row27658Orientation.signs 32 0xb2a3b253a253a3b2b5a2a35252baa3b9a296b2a5b284b593a2639253a352b490a390a950b0a5a265a052954065baa265b5939053954065bab593b6739053b781b28150314270b7409540b193b283b083657352739053534142314031827095409140b38421738073905391437632437182715071327021707310))).map Grid.toRows)
private def box27658_12_gram183_run0 : Option (Grid 12) := box27658_12_gram183_run0Rows.map Grid.ofRows
private theorem box27658_12_gram183_run0_eq : (box27658_12_gram177_right.bind (run row27658Orientation.signs 32 0xb2a3b253a253a3b2b5a2a35252baa3b9a296b2a5b284b593a2639253a352b490a390a950b0a5a265a052954065baa265b5939053954065bab593b6739053b781b28150314270b7409540b193b283b083657352739053534142314031827095409140b38421738073905391437632437182715071327021707310)) = box27658_12_gram183_run0 := by decide +kernel

private def box27658_12_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram183_run0.bind (run row27658Orientation.signs 29 0xb2a3b253a253a3b2b5a2a35252baa3b9a296b2a5b284b593a2639253a352b490a390a950b0a5a265a052954065baa265b5939053954065bab593))).map Grid.toRows)
private def box27658_12_gram183_run32 : Option (Grid 12) := box27658_12_gram183_run32Rows.map Grid.ofRows
private theorem box27658_12_gram183_run32_eq : (box27658_12_gram183_run0.bind (run row27658Orientation.signs 29 0xb2a3b253a253a3b2b5a2a35252baa3b9a296b2a5b284b593a2639253a352b490a390a950b0a5a265a052954065baa265b5939053954065bab593)) = box27658_12_gram183_run32 := by decide +kernel

private theorem box27658_12_gram183_run : box27658_12_gram177_right.bind (run row27658Orientation.signs 61 0xb2a3b253a253a3b2b5a2a35252baa3b9a296b2a5b284b593a2639253a352b490a390a950b0a5a265a052954065baa265b5939053954065bab593b6739053b781b28150314270b7409540b193b283b083657352739053534142314031827095409140b38421738073905391437632437182715071327021707310) = box27658_12_gram183_run32 :=
  run_from_eq row27658Orientation.signs 32 29 0xb2a3b253a253a3b2b5a2a35252baa3b9a296b2a5b284b593a2639253a352b490a390a950b0a5a265a052954065baa265b5939053954065bab593b6739053b781b28150314270b7409540b193b283b083657352739053534142314031827095409140b38421738073905391437632437182715071327021707310 box27658_12_gram183_run0_eq (box27658_12_gram183_run32_eq)

def box27658_12_gram183 : Tree 12 := .close 61 0xb2a3b253a253a3b2b5a2a35252baa3b9a296b2a5b284b593a2639253a352b490a390a950b0a5a265a052954065baa265b5939053954065bab593b6739053b781b28150314270b7409540b193b283b083657352739053534142314031827095409140b38421738073905391437632437182715071327021707310
private theorem box27658_12_gram183_checked : box27658_12_gram183.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram177_right = true :=
  Tree.checkToFrom_close_eq box27658_12_gram183_run (by decide +kernel)

def box27658_12_gram177 : Tree 12 := .split 10 0x9540854142314031547143715071327021707310 0 7 (119092227965824) box27658_12_gram178 box27658_12_gram183
theorem box27658_12_gram177_checked : box27658_12_gram177.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram176_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram177_run box27658_12_gram177_left_eq box27658_12_gram177_right_eq box27658_12_gram178_checked box27658_12_gram183_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
