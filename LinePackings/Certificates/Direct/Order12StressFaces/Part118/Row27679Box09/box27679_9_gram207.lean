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
private def box27679_9_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram193_right.bind (run row27679Orientation.signs 8 0xa187a8b7b781b741b193914390434031))).map Grid.toRows)
private def box27679_9_gram207_run0 : Option (Grid 12) := box27679_9_gram207_run0Rows.map Grid.ofRows
private theorem box27679_9_gram207_run0_eq : (box27679_9_gram193_right.bind (run row27679Orientation.signs 8 0xa187a8b7b781b741b193914390434031)) = box27679_9_gram207_run0 := by decide +kernel

private theorem box27679_9_gram207_run : box27679_9_gram193_right.bind (run row27679Orientation.signs 8 0xa187a8b7b781b741b193914390434031) = box27679_9_gram207_run0 :=
  box27679_9_gram207_run0_eq

private def box27679_9_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram207_run0 0 0 1 7 (-42264331386573) false).map Grid.toRows)
private def box27679_9_gram207_left : Option (Grid 12) := box27679_9_gram207_leftRows.map Grid.ofRows
private theorem box27679_9_gram207_left_eq : splitChild? row27679Orientation.signs box27679_9_gram207_run0 0 0 1 7 (-42264331386573) false = box27679_9_gram207_left := by decide +kernel

private def box27679_9_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram207_run0 0 0 1 7 (-42264331386573) true).map Grid.toRows)
private def box27679_9_gram207_right : Option (Grid 12) := box27679_9_gram207_rightRows.map Grid.ofRows
private theorem box27679_9_gram207_right_eq : splitChild? row27679Orientation.signs box27679_9_gram207_run0 0 0 1 7 (-42264331386573) true = box27679_9_gram207_right := by decide +kernel

private def box27679_9_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram207_left.bind (run row27679Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27679_9_gram208_run0 : Option (Grid 12) := box27679_9_gram208_run0Rows.map Grid.ofRows
private theorem box27679_9_gram208_run0_eq : (box27679_9_gram207_left.bind (run row27679Orientation.signs 1 0x7341)) = box27679_9_gram208_run0 := by decide +kernel

private theorem box27679_9_gram208_run : box27679_9_gram207_left.bind (run row27679Orientation.signs 1 0x7341) = box27679_9_gram208_run0 :=
  box27679_9_gram208_run0_eq

private def box27679_9_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram208_run0 0 0 3 4 (156774339299916) false).map Grid.toRows)
private def box27679_9_gram208_left : Option (Grid 12) := box27679_9_gram208_leftRows.map Grid.ofRows
private theorem box27679_9_gram208_left_eq : splitChild? row27679Orientation.signs box27679_9_gram208_run0 0 0 3 4 (156774339299916) false = box27679_9_gram208_left := by decide +kernel

private def box27679_9_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram208_run0 0 0 3 4 (156774339299916) true).map Grid.toRows)
private def box27679_9_gram208_right : Option (Grid 12) := box27679_9_gram208_rightRows.map Grid.ofRows
private theorem box27679_9_gram208_right_eq : splitChild? row27679Orientation.signs box27679_9_gram208_run0 0 0 3 4 (156774339299916) true = box27679_9_gram208_right := by decide +kernel

private def box27679_9_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram208_left.bind (run row27679Orientation.signs 7 0x327070949741b193914390434031))).map Grid.toRows)
private def box27679_9_gram209_run0 : Option (Grid 12) := box27679_9_gram209_run0Rows.map Grid.ofRows
private theorem box27679_9_gram209_run0_eq : (box27679_9_gram208_left.bind (run row27679Orientation.signs 7 0x327070949741b193914390434031)) = box27679_9_gram209_run0 := by decide +kernel

private theorem box27679_9_gram209_run : box27679_9_gram208_left.bind (run row27679Orientation.signs 7 0x327070949741b193914390434031) = box27679_9_gram209_run0 :=
  box27679_9_gram209_run0_eq

private def box27679_9_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram209_run0 0 0 1 7 (-51737793648902) false).map Grid.toRows)
private def box27679_9_gram209_left : Option (Grid 12) := box27679_9_gram209_leftRows.map Grid.ofRows
private theorem box27679_9_gram209_left_eq : splitChild? row27679Orientation.signs box27679_9_gram209_run0 0 0 1 7 (-51737793648902) false = box27679_9_gram209_left := by decide +kernel

private def box27679_9_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram209_run0 0 0 1 7 (-51737793648902) true).map Grid.toRows)
private def box27679_9_gram209_right : Option (Grid 12) := box27679_9_gram209_rightRows.map Grid.ofRows
private theorem box27679_9_gram209_right_eq : splitChild? row27679Orientation.signs box27679_9_gram209_run0 0 0 1 7 (-51737793648902) true = box27679_9_gram209_right := by decide +kernel

private def box27679_9_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram209_left.bind (run row27679Orientation.signs 32 0x60b9a087a09661a5a17580b4b084b06475a3a6737563a653607270627681a9b0b4907620631060b961a5a36586b4b084b064a6736173a34153416431b690b4906490b640762060b984a761a5a365b084b064a6736072b490a490649060b984a7a365b084b064a67376536072a47164715471a051a3415341504164315031b490a49084a761a5a175a365b08475a3a673756376535471a051a34153415041b490a49084a7a175a365b08475a3a6737532b6718671a4715471a371a051a34150415031a49061a5a17552737563526375818571a4715471a051534185ba84a7a187a087a17575a3a8715471a371a34150415031a187a175a8b475a37563b571a47154715341a17575a3a6735471a341617375637632a4715341a4903270a397a097a187a087a1758073756376535471974173417041))).map Grid.toRows)
private def box27679_9_gram210_run0 : Option (Grid 12) := box27679_9_gram210_run0Rows.map Grid.ofRows
private theorem box27679_9_gram210_run0_eq : (box27679_9_gram209_left.bind (run row27679Orientation.signs 32 0x60b9a087a09661a5a17580b4b084b06475a3a6737563a653607270627681a9b0b4907620631060b961a5a36586b4b084b064a6736173a34153416431b690b4906490b640762060b984a761a5a365b084b064a6736072b490a490649060b984a7a365b084b064a67376536072a47164715471a051a3415341504164315031b490a49084a761a5a175a365b08475a3a673756376535471a051a34153415041b490a49084a7a175a365b08475a3a6737532b6718671a4715471a371a051a34150415031a49061a5a17552737563526375818571a4715471a051534185ba84a7a187a087a17575a3a8715471a371a34150415031a187a175a8b475a37563b571a47154715341a17575a3a6735471a341617375637632a4715341a4903270a397a097a187a087a1758073756376535471974173417041)) = box27679_9_gram210_run0 := by decide +kernel

private def box27679_9_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram210_run0.bind (run row27679Orientation.signs 32 0x60b9a087a09661a5a17580b4b084b06475a3a6737563a653607270627681a9b0b4907620631060b961a5a36586b4b084b064a6736173a34153416431b690b4906490b640762060b984a761a5a365b084b064a6736072b490a490649060b984a7a365b084b064a67376536072a47164715471a051a3415341504164315031b490a49084a761a5a175a365b08475a3a673756376535471a051a34153415041b490a49084a7a175a365b08475a3a6737532b6718671a4715471a371a051a34150415031a49061a5a17552737563526375818571a4715471a051534185ba84a7a187a087a17575a3a8715471a371a34150415031a187))).map Grid.toRows)
private def box27679_9_gram210_run32 : Option (Grid 12) := box27679_9_gram210_run32Rows.map Grid.ofRows
private theorem box27679_9_gram210_run32_eq : (box27679_9_gram210_run0.bind (run row27679Orientation.signs 32 0x60b9a087a09661a5a17580b4b084b06475a3a6737563a653607270627681a9b0b4907620631060b961a5a36586b4b084b064a6736173a34153416431b690b4906490b640762060b984a761a5a365b084b064a6736072b490a490649060b984a7a365b084b064a67376536072a47164715471a051a3415341504164315031b490a49084a761a5a175a365b08475a3a673756376535471a051a34153415041b490a49084a7a175a365b08475a3a6737532b6718671a4715471a371a051a34150415031a49061a5a17552737563526375818571a4715471a051534185ba84a7a187a087a17575a3a8715471a371a34150415031a187)) = box27679_9_gram210_run32 := by decide +kernel

private def box27679_9_gram210_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram210_run32.bind (run row27679Orientation.signs 32 0x60b9a087a09661a5a17580b4b084b06475a3a6737563a653607270627681a9b0b4907620631060b961a5a36586b4b084b064a6736173a34153416431b690b4906490b640762060b984a761a5a365b084b064a6736072b490a490649060b984a7a365b084b064a67376536072a47164715471a051a3415341504164315031b490a49084a761a5a175a365b08475a3a673756376535471a051a34153415041b490a49084a7a175a365b08475a3a6737532b6718671))).map Grid.toRows)
private def box27679_9_gram210_run64 : Option (Grid 12) := box27679_9_gram210_run64Rows.map Grid.ofRows
private theorem box27679_9_gram210_run64_eq : (box27679_9_gram210_run32.bind (run row27679Orientation.signs 32 0x60b9a087a09661a5a17580b4b084b06475a3a6737563a653607270627681a9b0b4907620631060b961a5a36586b4b084b064a6736173a34153416431b690b4906490b640762060b984a761a5a365b084b064a6736072b490a490649060b984a7a365b084b064a67376536072a47164715471a051a3415341504164315031b490a49084a761a5a175a365b08475a3a673756376535471a051a34153415041b490a49084a7a175a365b08475a3a6737532b6718671)) = box27679_9_gram210_run64 := by decide +kernel

private def box27679_9_gram210_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram210_run64.bind (run row27679Orientation.signs 32 0x60b9a087a09661a5a17580b4b084b06475a3a6737563a653607270627681a9b0b4907620631060b961a5a36586b4b084b064a6736173a34153416431b690b4906490b640762060b984a761a5a365b084b064a6736072b490a490649060b984a7a365b084b064a67376536072a47164715471a051))).map Grid.toRows)
private def box27679_9_gram210_run96 : Option (Grid 12) := box27679_9_gram210_run96Rows.map Grid.ofRows
private theorem box27679_9_gram210_run96_eq : (box27679_9_gram210_run64.bind (run row27679Orientation.signs 32 0x60b9a087a09661a5a17580b4b084b06475a3a6737563a653607270627681a9b0b4907620631060b961a5a36586b4b084b064a6736173a34153416431b690b4906490b640762060b984a761a5a365b084b064a6736072b490a490649060b984a7a365b084b064a67376536072a47164715471a051)) = box27679_9_gram210_run96 := by decide +kernel

private def box27679_9_gram210_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram210_run96.bind (run row27679Orientation.signs 26 0x60b9a087a09661a5a17580b4b084b06475a3a6737563a653607270627681a9b0b4907620631060b961a5a36586b4b084b064a673))).map Grid.toRows)
private def box27679_9_gram210_run128 : Option (Grid 12) := box27679_9_gram210_run128Rows.map Grid.ofRows
private theorem box27679_9_gram210_run128_eq : (box27679_9_gram210_run96.bind (run row27679Orientation.signs 26 0x60b9a087a09661a5a17580b4b084b06475a3a6737563a653607270627681a9b0b4907620631060b961a5a36586b4b084b064a673)) = box27679_9_gram210_run128 := by decide +kernel

private theorem box27679_9_gram210_run : box27679_9_gram209_left.bind (run row27679Orientation.signs 154 0x60b9a087a09661a5a17580b4b084b06475a3a6737563a653607270627681a9b0b4907620631060b961a5a36586b4b084b064a6736173a34153416431b690b4906490b640762060b984a761a5a365b084b064a6736072b490a490649060b984a7a365b084b064a67376536072a47164715471a051a3415341504164315031b490a49084a761a5a175a365b08475a3a673756376535471a051a34153415041b490a49084a7a175a365b08475a3a6737532b6718671a4715471a371a051a34150415031a49061a5a17552737563526375818571a4715471a051534185ba84a7a187a087a17575a3a8715471a371a34150415031a187a175a8b475a37563b571a47154715341a17575a3a6735471a341617375637632a4715341a4903270a397a097a187a087a1758073756376535471974173417041) = box27679_9_gram210_run128 :=
  run_from_eq row27679Orientation.signs 32 122 0x60b9a087a09661a5a17580b4b084b06475a3a6737563a653607270627681a9b0b4907620631060b961a5a36586b4b084b064a6736173a34153416431b690b4906490b640762060b984a761a5a365b084b064a6736072b490a490649060b984a7a365b084b064a67376536072a47164715471a051a3415341504164315031b490a49084a761a5a175a365b08475a3a673756376535471a051a34153415041b490a49084a7a175a365b08475a3a6737532b6718671a4715471a371a051a34150415031a49061a5a17552737563526375818571a4715471a051534185ba84a7a187a087a17575a3a8715471a371a34150415031a187a175a8b475a37563b571a47154715341a17575a3a6735471a341617375637632a4715341a4903270a397a097a187a087a1758073756376535471974173417041 box27679_9_gram210_run0_eq (run_from_eq row27679Orientation.signs 32 90 0x60b9a087a09661a5a17580b4b084b06475a3a6737563a653607270627681a9b0b4907620631060b961a5a36586b4b084b064a6736173a34153416431b690b4906490b640762060b984a761a5a365b084b064a6736072b490a490649060b984a7a365b084b064a67376536072a47164715471a051a3415341504164315031b490a49084a761a5a175a365b08475a3a673756376535471a051a34153415041b490a49084a7a175a365b08475a3a6737532b6718671a4715471a371a051a34150415031a49061a5a17552737563526375818571a4715471a051534185ba84a7a187a087a17575a3a8715471a371a34150415031a187 box27679_9_gram210_run32_eq (run_from_eq row27679Orientation.signs 32 58 0x60b9a087a09661a5a17580b4b084b06475a3a6737563a653607270627681a9b0b4907620631060b961a5a36586b4b084b064a6736173a34153416431b690b4906490b640762060b984a761a5a365b084b064a6736072b490a490649060b984a7a365b084b064a67376536072a47164715471a051a3415341504164315031b490a49084a761a5a175a365b08475a3a673756376535471a051a34153415041b490a49084a7a175a365b08475a3a6737532b6718671 box27679_9_gram210_run64_eq (run_from_eq row27679Orientation.signs 32 26 0x60b9a087a09661a5a17580b4b084b06475a3a6737563a653607270627681a9b0b4907620631060b961a5a36586b4b084b064a6736173a34153416431b690b4906490b640762060b984a761a5a365b084b064a6736072b490a490649060b984a7a365b084b064a67376536072a47164715471a051 box27679_9_gram210_run96_eq (box27679_9_gram210_run128_eq))))

private def box27679_9_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram210_run128 0 0 3 4 (151809042441708) false).map Grid.toRows)
private def box27679_9_gram210_left : Option (Grid 12) := box27679_9_gram210_leftRows.map Grid.ofRows
private theorem box27679_9_gram210_left_eq : splitChild? row27679Orientation.signs box27679_9_gram210_run128 0 0 3 4 (151809042441708) false = box27679_9_gram210_left := by decide +kernel

private def box27679_9_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram210_run128 0 0 3 4 (151809042441708) true).map Grid.toRows)
private def box27679_9_gram210_right : Option (Grid 12) := box27679_9_gram210_rightRows.map Grid.ofRows
private theorem box27679_9_gram210_right_eq : splitChild? row27679Orientation.signs box27679_9_gram210_run128 0 0 3 4 (151809042441708) true = box27679_9_gram210_right := by decide +kernel

private def box27679_9_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram210_left.bind (run row27679Orientation.signs 4 0xa651a690a9606130))).map Grid.toRows)
private def box27679_9_gram211_run0 : Option (Grid 12) := box27679_9_gram211_run0Rows.map Grid.ofRows
private theorem box27679_9_gram211_run0_eq : (box27679_9_gram210_left.bind (run row27679Orientation.signs 4 0xa651a690a9606130)) = box27679_9_gram211_run0 := by decide +kernel

private theorem box27679_9_gram211_run : box27679_9_gram210_left.bind (run row27679Orientation.signs 4 0xa651a690a9606130) = box27679_9_gram211_run0 :=
  box27679_9_gram211_run0_eq

def box27679_9_gram211 : Tree 12 := .close 4 0xa651a690a9606130
private theorem box27679_9_gram211_checked : box27679_9_gram211.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram210_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram211_run (by decide +kernel)

private def box27679_9_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram210_right.bind (run row27679Orientation.signs 4 0xa651a690a9606130))).map Grid.toRows)
private def box27679_9_gram212_run0 : Option (Grid 12) := box27679_9_gram212_run0Rows.map Grid.ofRows
private theorem box27679_9_gram212_run0_eq : (box27679_9_gram210_right.bind (run row27679Orientation.signs 4 0xa651a690a9606130)) = box27679_9_gram212_run0 := by decide +kernel

private theorem box27679_9_gram212_run : box27679_9_gram210_right.bind (run row27679Orientation.signs 4 0xa651a690a9606130) = box27679_9_gram212_run0 :=
  box27679_9_gram212_run0_eq

def box27679_9_gram212 : Tree 12 := .close 4 0xa651a690a9606130
private theorem box27679_9_gram212_checked : box27679_9_gram212.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram210_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram212_run (by decide +kernel)

def box27679_9_gram210 : Tree 12 := .split 154 0x60b9a087a09661a5a17580b4b084b06475a3a6737563a653607270627681a9b0b4907620631060b961a5a36586b4b084b064a6736173a34153416431b690b4906490b640762060b984a761a5a365b084b064a6736072b490a490649060b984a7a365b084b064a67376536072a47164715471a051a3415341504164315031b490a49084a761a5a175a365b08475a3a673756376535471a051a34153415041b490a49084a7a175a365b08475a3a6737532b6718671a4715471a371a051a34150415031a49061a5a17552737563526375818571a4715471a051534185ba84a7a187a087a17575a3a8715471a371a34150415031a187a175a8b475a37563b571a47154715341a17575a3a6735471a341617375637632a4715341a4903270a397a097a187a087a1758073756376535471974173417041 3 4 (151809042441708) box27679_9_gram211 box27679_9_gram212
private theorem box27679_9_gram210_checked : box27679_9_gram210.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram209_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram210_run box27679_9_gram210_left_eq box27679_9_gram210_right_eq box27679_9_gram211_checked box27679_9_gram212_checked

private def box27679_9_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram209_right.bind (run row27679Orientation.signs 18 0x71a5a175756376323210a18721735341327021303210a8b72173b7815471734170417031))).map Grid.toRows)
private def box27679_9_gram213_run0 : Option (Grid 12) := box27679_9_gram213_run0Rows.map Grid.ofRows
private theorem box27679_9_gram213_run0_eq : (box27679_9_gram209_right.bind (run row27679Orientation.signs 18 0x71a5a175756376323210a18721735341327021303210a8b72173b7815471734170417031)) = box27679_9_gram213_run0 := by decide +kernel

private theorem box27679_9_gram213_run : box27679_9_gram209_right.bind (run row27679Orientation.signs 18 0x71a5a175756376323210a18721735341327021303210a8b72173b7815471734170417031) = box27679_9_gram213_run0 :=
  box27679_9_gram213_run0_eq

def box27679_9_gram213 : Tree 12 := .close 18 0x71a5a175756376323210a18721735341327021303210a8b72173b7815471734170417031
private theorem box27679_9_gram213_checked : box27679_9_gram213.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram209_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram213_run (by decide +kernel)

def box27679_9_gram209 : Tree 12 := .split 7 0x327070949741b193914390434031 1 7 (-51737793648902) box27679_9_gram210 box27679_9_gram213
private theorem box27679_9_gram209_checked : box27679_9_gram209.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram208_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram209_run box27679_9_gram209_left_eq box27679_9_gram209_right_eq box27679_9_gram210_checked box27679_9_gram213_checked

private def box27679_9_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram208_right.bind (run row27679Orientation.signs 32 0xa187a17575a32173a3415341213032102173a471547121303210a8b72173b781213032102130a187b18421733270a397709497419140819398439143904373414031))).map Grid.toRows)
private def box27679_9_gram214_run0 : Option (Grid 12) := box27679_9_gram214_run0Rows.map Grid.ofRows
private theorem box27679_9_gram214_run0_eq : (box27679_9_gram208_right.bind (run row27679Orientation.signs 32 0xa187a17575a32173a3415341213032102173a471547121303210a8b72173b781213032102130a187b18421733270a397709497419140819398439143904373414031)) = box27679_9_gram214_run0 := by decide +kernel

private def box27679_9_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram214_run0.bind (run row27679Orientation.signs 1 0xa187))).map Grid.toRows)
private def box27679_9_gram214_run32 : Option (Grid 12) := box27679_9_gram214_run32Rows.map Grid.ofRows
private theorem box27679_9_gram214_run32_eq : (box27679_9_gram214_run0.bind (run row27679Orientation.signs 1 0xa187)) = box27679_9_gram214_run32 := by decide +kernel

private theorem box27679_9_gram214_run : box27679_9_gram208_right.bind (run row27679Orientation.signs 33 0xa187a17575a32173a3415341213032102173a471547121303210a8b72173b781213032102130a187b18421733270a397709497419140819398439143904373414031) = box27679_9_gram214_run32 :=
  run_from_eq row27679Orientation.signs 32 1 0xa187a17575a32173a3415341213032102173a471547121303210a8b72173b781213032102130a187b18421733270a397709497419140819398439143904373414031 box27679_9_gram214_run0_eq (box27679_9_gram214_run32_eq)

private def box27679_9_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram214_run32 0 0 1 7 (-51737793648902) false).map Grid.toRows)
private def box27679_9_gram214_left : Option (Grid 12) := box27679_9_gram214_leftRows.map Grid.ofRows
private theorem box27679_9_gram214_left_eq : splitChild? row27679Orientation.signs box27679_9_gram214_run32 0 0 1 7 (-51737793648902) false = box27679_9_gram214_left := by decide +kernel

private def box27679_9_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram214_run32 0 0 1 7 (-51737793648902) true).map Grid.toRows)
private def box27679_9_gram214_right : Option (Grid 12) := box27679_9_gram214_rightRows.map Grid.ofRows
private theorem box27679_9_gram214_right_eq : splitChild? row27679Orientation.signs box27679_9_gram214_run32 0 0 1 7 (-51737793648902) true = box27679_9_gram214_right := by decide +kernel

private def box27679_9_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram214_left.bind (run row27679Orientation.signs 24 0x1063607276317031603161a5a165a67361737632a3413210a397a187a17575a32173a871a4719741a341734121303210))).map Grid.toRows)
private def box27679_9_gram215_run0 : Option (Grid 12) := box27679_9_gram215_run0Rows.map Grid.ofRows
private theorem box27679_9_gram215_run0_eq : (box27679_9_gram214_left.bind (run row27679Orientation.signs 24 0x1063607276317031603161a5a165a67361737632a3413210a397a187a17575a32173a871a4719741a341734121303210)) = box27679_9_gram215_run0 := by decide +kernel

private theorem box27679_9_gram215_run : box27679_9_gram214_left.bind (run row27679Orientation.signs 24 0x1063607276317031603161a5a165a67361737632a3413210a397a187a17575a32173a871a4719741a341734121303210) = box27679_9_gram215_run0 :=
  box27679_9_gram215_run0_eq

def box27679_9_gram215 : Tree 12 := .close 24 0x1063607276317031603161a5a165a67361737632a3413210a397a187a17575a32173a871a4719741a341734121303210
private theorem box27679_9_gram215_checked : box27679_9_gram215.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram214_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram215_run (by decide +kernel)

private def box27679_9_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram214_right.bind (run row27679Orientation.signs 14 0x716575a361737632a34153413210a397a1872173a471547197417341))).map Grid.toRows)
private def box27679_9_gram216_run0 : Option (Grid 12) := box27679_9_gram216_run0Rows.map Grid.ofRows
private theorem box27679_9_gram216_run0_eq : (box27679_9_gram214_right.bind (run row27679Orientation.signs 14 0x716575a361737632a34153413210a397a1872173a471547197417341)) = box27679_9_gram216_run0 := by decide +kernel

private theorem box27679_9_gram216_run : box27679_9_gram214_right.bind (run row27679Orientation.signs 14 0x716575a361737632a34153413210a397a1872173a471547197417341) = box27679_9_gram216_run0 :=
  box27679_9_gram216_run0_eq

def box27679_9_gram216 : Tree 12 := .close 14 0x716575a361737632a34153413210a397a1872173a471547197417341
private theorem box27679_9_gram216_checked : box27679_9_gram216.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram214_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram216_run (by decide +kernel)

def box27679_9_gram214 : Tree 12 := .split 33 0xa187a17575a32173a3415341213032102173a471547121303210a8b72173b781213032102130a187b18421733270a397709497419140819398439143904373414031 1 7 (-51737793648902) box27679_9_gram215 box27679_9_gram216
private theorem box27679_9_gram214_checked : box27679_9_gram214.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram208_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram214_run box27679_9_gram214_left_eq box27679_9_gram214_right_eq box27679_9_gram215_checked box27679_9_gram216_checked

def box27679_9_gram208 : Tree 12 := .split 1 0x7341 3 4 (156774339299916) box27679_9_gram209 box27679_9_gram214
private theorem box27679_9_gram208_checked : box27679_9_gram208.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram207_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram208_run box27679_9_gram208_left_eq box27679_9_gram208_right_eq box27679_9_gram209_checked box27679_9_gram214_checked

private def box27679_9_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram207_right.bind (run row27679Orientation.signs 30 0xa175756376327581857153418531321085baa8b75493b573217375a1b7815341327021303210a187a8b47094b174a1742173a4718471547197417341))).map Grid.toRows)
private def box27679_9_gram217_run0 : Option (Grid 12) := box27679_9_gram217_run0Rows.map Grid.ofRows
private theorem box27679_9_gram217_run0_eq : (box27679_9_gram207_right.bind (run row27679Orientation.signs 30 0xa175756376327581857153418531321085baa8b75493b573217375a1b7815341327021303210a187a8b47094b174a1742173a4718471547197417341)) = box27679_9_gram217_run0 := by decide +kernel

private theorem box27679_9_gram217_run : box27679_9_gram207_right.bind (run row27679Orientation.signs 30 0xa175756376327581857153418531321085baa8b75493b573217375a1b7815341327021303210a187a8b47094b174a1742173a4718471547197417341) = box27679_9_gram217_run0 :=
  box27679_9_gram217_run0_eq

def box27679_9_gram217 : Tree 12 := .close 30 0xa175756376327581857153418531321085baa8b75493b573217375a1b7815341327021303210a187a8b47094b174a1742173a4718471547197417341
private theorem box27679_9_gram217_checked : box27679_9_gram217.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram207_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram217_run (by decide +kernel)

def box27679_9_gram207 : Tree 12 := .split 8 0xa187a8b7b781b741b193914390434031 1 7 (-42264331386573) box27679_9_gram208 box27679_9_gram217
theorem box27679_9_gram207_checked : box27679_9_gram207.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram193_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram207_run box27679_9_gram207_left_eq box27679_9_gram207_right_eq box27679_9_gram208_checked box27679_9_gram217_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
