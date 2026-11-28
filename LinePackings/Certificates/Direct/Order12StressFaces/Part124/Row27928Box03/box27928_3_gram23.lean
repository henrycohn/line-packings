module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box03.Bounds

/-! # Gram checks for row 27928 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27928_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram1_right.bind (run row27928Orientation.signs 4 0x9162219091622190))).map Grid.toRows)
private def box27928_3_gram23_run0 : Option (Grid 12) := box27928_3_gram23_run0Rows.map Grid.ofRows
private theorem box27928_3_gram23_run0_eq : (box27928_3_gram1_right.bind (run row27928Orientation.signs 4 0x9162219091622190)) = box27928_3_gram23_run0 := by decide +kernel

private theorem box27928_3_gram23_run : box27928_3_gram1_right.bind (run row27928Orientation.signs 4 0x9162219091622190) = box27928_3_gram23_run0 :=
  box27928_3_gram23_run0_eq

private def box27928_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_3_gram23_run0 0 0 1 9 (59816600478386) false).map Grid.toRows)
private def box27928_3_gram23_left : Option (Grid 12) := box27928_3_gram23_leftRows.map Grid.ofRows
private theorem box27928_3_gram23_left_eq : splitChild? row27928Orientation.signs box27928_3_gram23_run0 0 0 1 9 (59816600478386) false = box27928_3_gram23_left := by decide +kernel

private def box27928_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_3_gram23_run0 0 0 1 9 (59816600478386) true).map Grid.toRows)
private def box27928_3_gram23_right : Option (Grid 12) := box27928_3_gram23_rightRows.map Grid.ofRows
private theorem box27928_3_gram23_right_eq : splitChild? row27928Orientation.signs box27928_3_gram23_run0 0 0 1 9 (59816600478386) true = box27928_3_gram23_right := by decide +kernel

private def box27928_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram23_left.bind (run row27928Orientation.signs 4 0x6192a16282912190))).map Grid.toRows)
private def box27928_3_gram24_run0 : Option (Grid 12) := box27928_3_gram24_run0Rows.map Grid.ofRows
private theorem box27928_3_gram24_run0_eq : (box27928_3_gram23_left.bind (run row27928Orientation.signs 4 0x6192a16282912190)) = box27928_3_gram24_run0 := by decide +kernel

private theorem box27928_3_gram24_run : box27928_3_gram23_left.bind (run row27928Orientation.signs 4 0x6192a16282912190) = box27928_3_gram24_run0 :=
  box27928_3_gram24_run0_eq

private def box27928_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_3_gram24_run0 0 0 1 6 (117975497657187) false).map Grid.toRows)
private def box27928_3_gram24_left : Option (Grid 12) := box27928_3_gram24_leftRows.map Grid.ofRows
private theorem box27928_3_gram24_left_eq : splitChild? row27928Orientation.signs box27928_3_gram24_run0 0 0 1 6 (117975497657187) false = box27928_3_gram24_left := by decide +kernel

private def box27928_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_3_gram24_run0 0 0 1 6 (117975497657187) true).map Grid.toRows)
private def box27928_3_gram24_right : Option (Grid 12) := box27928_3_gram24_rightRows.map Grid.ofRows
private theorem box27928_3_gram24_right_eq : splitChild? row27928Orientation.signs box27928_3_gram24_run0 0 0 1 6 (117975497657187) true = box27928_3_gram24_right := by decide +kernel

private def box27928_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram24_left.bind (run row27928Orientation.signs 1 0x8621))).map Grid.toRows)
private def box27928_3_gram25_run0 : Option (Grid 12) := box27928_3_gram25_run0Rows.map Grid.ofRows
private theorem box27928_3_gram25_run0_eq : (box27928_3_gram24_left.bind (run row27928Orientation.signs 1 0x8621)) = box27928_3_gram25_run0 := by decide +kernel

private theorem box27928_3_gram25_run : box27928_3_gram24_left.bind (run row27928Orientation.signs 1 0x8621) = box27928_3_gram25_run0 :=
  box27928_3_gram25_run0_eq

private def box27928_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_3_gram25_run0 0 0 1 9 (40653560427075) false).map Grid.toRows)
private def box27928_3_gram25_left : Option (Grid 12) := box27928_3_gram25_leftRows.map Grid.ofRows
private theorem box27928_3_gram25_left_eq : splitChild? row27928Orientation.signs box27928_3_gram25_run0 0 0 1 9 (40653560427075) false = box27928_3_gram25_left := by decide +kernel

private def box27928_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_3_gram25_run0 0 0 1 9 (40653560427075) true).map Grid.toRows)
private def box27928_3_gram25_right : Option (Grid 12) := box27928_3_gram25_rightRows.map Grid.ofRows
private theorem box27928_3_gram25_right_eq : splitChild? row27928Orientation.signs box27928_3_gram25_run0 0 0 1 9 (40653560427075) true = box27928_3_gram25_right := by decide +kernel

private def box27928_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram25_left.bind (run row27928Orientation.signs 19 0x8463649184a9526194a0a06294a18691a296a1968193608386914391a2918091609192619031))).map Grid.toRows)
private def box27928_3_gram26_run0 : Option (Grid 12) := box27928_3_gram26_run0Rows.map Grid.ofRows
private theorem box27928_3_gram26_run0_eq : (box27928_3_gram25_left.bind (run row27928Orientation.signs 19 0x8463649184a9526194a0a06294a18691a296a1968193608386914391a2918091609192619031)) = box27928_3_gram26_run0 := by decide +kernel

private theorem box27928_3_gram26_run : box27928_3_gram25_left.bind (run row27928Orientation.signs 19 0x8463649184a9526194a0a06294a18691a296a1968193608386914391a2918091609192619031) = box27928_3_gram26_run0 :=
  box27928_3_gram26_run0_eq

private def box27928_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_3_gram26_run0 0 0 1 6 (102647082200238) false).map Grid.toRows)
private def box27928_3_gram26_left : Option (Grid 12) := box27928_3_gram26_leftRows.map Grid.ofRows
private theorem box27928_3_gram26_left_eq : splitChild? row27928Orientation.signs box27928_3_gram26_run0 0 0 1 6 (102647082200238) false = box27928_3_gram26_left := by decide +kernel

private def box27928_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_3_gram26_run0 0 0 1 6 (102647082200238) true).map Grid.toRows)
private def box27928_3_gram26_right : Option (Grid 12) := box27928_3_gram26_rightRows.map Grid.ofRows
private theorem box27928_3_gram26_right_eq : splitChild? row27928Orientation.signs box27928_3_gram26_run0 0 0 1 6 (102647082200238) true = box27928_3_gram26_right := by decide +kernel

private def box27928_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram26_left.bind (run row27928Orientation.signs 31 0x42b7b253b491b398b986b486b186b165b983b6538491649142915361326163a9b398b986b983b65394a1a391a196b386b685856386918561536152612190))).map Grid.toRows)
private def box27928_3_gram27_run0 : Option (Grid 12) := box27928_3_gram27_run0Rows.map Grid.ofRows
private theorem box27928_3_gram27_run0_eq : (box27928_3_gram26_left.bind (run row27928Orientation.signs 31 0x42b7b253b491b398b986b486b186b165b983b6538491649142915361326163a9b398b986b983b65394a1a391a196b386b685856386918561536152612190)) = box27928_3_gram27_run0 := by decide +kernel

private theorem box27928_3_gram27_run : box27928_3_gram26_left.bind (run row27928Orientation.signs 31 0x42b7b253b491b398b986b486b186b165b983b6538491649142915361326163a9b398b986b983b65394a1a391a196b386b685856386918561536152612190) = box27928_3_gram27_run0 :=
  box27928_3_gram27_run0_eq

def box27928_3_gram27 : Tree 12 := .close 31 0x42b7b253b491b398b986b486b186b165b983b6538491649142915361326163a9b398b986b983b65394a1a391a196b386b685856386918561536152612190
private theorem box27928_3_gram27_checked : box27928_3_gram27.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box27928_3_gram27_run (by decide +kernel)

private def box27928_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram26_right.bind (run row27928Orientation.signs 32 0x9421942042b7b253b49194a0b486b386b186b983b65384916491409194a0b386b6534091532194a0b398b983a062a2962196b386b685b1658563b9538691609195618561926152613261603195212190))).map Grid.toRows)
private def box27928_3_gram28_run0 : Option (Grid 12) := box27928_3_gram28_run0Rows.map Grid.ofRows
private theorem box27928_3_gram28_run0_eq : (box27928_3_gram26_right.bind (run row27928Orientation.signs 32 0x9421942042b7b253b49194a0b486b386b186b983b65384916491409194a0b386b6534091532194a0b398b983a062a2962196b386b685b1658563b9538691609195618561926152613261603195212190)) = box27928_3_gram28_run0 := by decide +kernel

private def box27928_3_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram28_run0.bind (run row27928Orientation.signs 8 0x9421942042b7b253b49194a0b486b386))).map Grid.toRows)
private def box27928_3_gram28_run32 : Option (Grid 12) := box27928_3_gram28_run32Rows.map Grid.ofRows
private theorem box27928_3_gram28_run32_eq : (box27928_3_gram28_run0.bind (run row27928Orientation.signs 8 0x9421942042b7b253b49194a0b486b386)) = box27928_3_gram28_run32 := by decide +kernel

private theorem box27928_3_gram28_run : box27928_3_gram26_right.bind (run row27928Orientation.signs 40 0x9421942042b7b253b49194a0b486b386b186b983b65384916491409194a0b386b6534091532194a0b398b983a062a2962196b386b685b1658563b9538691609195618561926152613261603195212190) = box27928_3_gram28_run32 :=
  run_from_eq row27928Orientation.signs 32 8 0x9421942042b7b253b49194a0b486b386b186b983b65384916491409194a0b386b6534091532194a0b398b983a062a2962196b386b685b1658563b9538691609195618561926152613261603195212190 box27928_3_gram28_run0_eq (box27928_3_gram28_run32_eq)

def box27928_3_gram28 : Tree 12 := .close 40 0x9421942042b7b253b49194a0b486b386b186b983b65384916491409194a0b386b6534091532194a0b398b983a062a2962196b386b685b1658563b9538691609195618561926152613261603195212190
private theorem box27928_3_gram28_checked : box27928_3_gram28.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box27928_3_gram28_run (by decide +kernel)

def box27928_3_gram26 : Tree 12 := .split 19 0x8463649184a9526194a0a06294a18691a296a1968193608386914391a2918091609192619031 1 6 (102647082200238) box27928_3_gram27 box27928_3_gram28
private theorem box27928_3_gram26_checked : box27928_3_gram26.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram25_left = true :=
  Tree.checkToFrom_split_eq box27928_3_gram26_run box27928_3_gram26_left_eq box27928_3_gram26_right_eq box27928_3_gram27_checked box27928_3_gram28_checked

private def box27928_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram25_right.bind (run row27928Orientation.signs 32 0x904242914091942042b7b486b283b463b653847284916491429194a063a9b386a386b6858463a0626491a39143914091856132618621852194a02190a296908352636092a0628691829132918091926121908410a296a196819360926391a29180919261903160212190))).map Grid.toRows)
private def box27928_3_gram29_run0 : Option (Grid 12) := box27928_3_gram29_run0Rows.map Grid.ofRows
private theorem box27928_3_gram29_run0_eq : (box27928_3_gram25_right.bind (run row27928Orientation.signs 32 0x904242914091942042b7b486b283b463b653847284916491429194a063a9b386a386b6858463a0626491a39143914091856132618621852194a02190a296908352636092a0628691829132918091926121908410a296a196819360926391a29180919261903160212190)) = box27928_3_gram29_run0 := by decide +kernel

private def box27928_3_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram29_run0.bind (run row27928Orientation.signs 21 0x904242914091942042b7b486b283b463b653847284916491429194a063a9b386a386b6858463a0626491))).map Grid.toRows)
private def box27928_3_gram29_run32 : Option (Grid 12) := box27928_3_gram29_run32Rows.map Grid.ofRows
private theorem box27928_3_gram29_run32_eq : (box27928_3_gram29_run0.bind (run row27928Orientation.signs 21 0x904242914091942042b7b486b283b463b653847284916491429194a063a9b386a386b6858463a0626491)) = box27928_3_gram29_run32 := by decide +kernel

private theorem box27928_3_gram29_run : box27928_3_gram25_right.bind (run row27928Orientation.signs 53 0x904242914091942042b7b486b283b463b653847284916491429194a063a9b386a386b6858463a0626491a39143914091856132618621852194a02190a296908352636092a0628691829132918091926121908410a296a196819360926391a29180919261903160212190) = box27928_3_gram29_run32 :=
  run_from_eq row27928Orientation.signs 32 21 0x904242914091942042b7b486b283b463b653847284916491429194a063a9b386a386b6858463a0626491a39143914091856132618621852194a02190a296908352636092a0628691829132918091926121908410a296a196819360926391a29180919261903160212190 box27928_3_gram29_run0_eq (box27928_3_gram29_run32_eq)

def box27928_3_gram29 : Tree 12 := .close 53 0x904242914091942042b7b486b283b463b653847284916491429194a063a9b386a386b6858463a0626491a39143914091856132618621852194a02190a296908352636092a0628691829132918091926121908410a296a196819360926391a29180919261903160212190
private theorem box27928_3_gram29_checked : box27928_3_gram29.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box27928_3_gram29_run (by decide +kernel)

def box27928_3_gram25 : Tree 12 := .split 1 0x8621 1 9 (40653560427075) box27928_3_gram26 box27928_3_gram29
private theorem box27928_3_gram25_checked : box27928_3_gram25.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box27928_3_gram25_run box27928_3_gram25_left_eq box27928_3_gram25_right_eq box27928_3_gram26_checked box27928_3_gram29_checked

private def box27928_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram24_right.bind (run row27928Orientation.signs 32 0x86b4b684b463b653b4728472869184916491439182914291b25142516321532194a054a0219081308410b398b198a596b16580935263b953b653b25363926192b382a062863295329132a2918291a0915261952163215321a0219021602150212190912092103210a1962196b28361929162a2919461926152613261))).map Grid.toRows)
private def box27928_3_gram30_run0 : Option (Grid 12) := box27928_3_gram30_run0Rows.map Grid.ofRows
private theorem box27928_3_gram30_run0_eq : (box27928_3_gram24_right.bind (run row27928Orientation.signs 32 0x86b4b684b463b653b4728472869184916491439182914291b25142516321532194a054a0219081308410b398b198a596b16580935263b953b653b25363926192b382a062863295329132a2918291a0915261952163215321a0219021602150212190912092103210a1962196b28361929162a2919461926152613261)) = box27928_3_gram30_run0 := by decide +kernel

private def box27928_3_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram30_run0.bind (run row27928Orientation.signs 30 0x86b4b684b463b653b4728472869184916491439182914291b25142516321532194a054a0219081308410b398b198a596b16580935263b953b653b253))).map Grid.toRows)
private def box27928_3_gram30_run32 : Option (Grid 12) := box27928_3_gram30_run32Rows.map Grid.ofRows
private theorem box27928_3_gram30_run32_eq : (box27928_3_gram30_run0.bind (run row27928Orientation.signs 30 0x86b4b684b463b653b4728472869184916491439182914291b25142516321532194a054a0219081308410b398b198a596b16580935263b953b653b253)) = box27928_3_gram30_run32 := by decide +kernel

private theorem box27928_3_gram30_run : box27928_3_gram24_right.bind (run row27928Orientation.signs 62 0x86b4b684b463b653b4728472869184916491439182914291b25142516321532194a054a0219081308410b398b198a596b16580935263b953b653b25363926192b382a062863295329132a2918291a0915261952163215321a0219021602150212190912092103210a1962196b28361929162a2919461926152613261) = box27928_3_gram30_run32 :=
  run_from_eq row27928Orientation.signs 32 30 0x86b4b684b463b653b4728472869184916491439182914291b25142516321532194a054a0219081308410b398b198a596b16580935263b953b653b25363926192b382a062863295329132a2918291a0915261952163215321a0219021602150212190912092103210a1962196b28361929162a2919461926152613261 box27928_3_gram30_run0_eq (box27928_3_gram30_run32_eq)

def box27928_3_gram30 : Tree 12 := .close 62 0x86b4b684b463b653b4728472869184916491439182914291b25142516321532194a054a0219081308410b398b198a596b16580935263b953b653b25363926192b382a062863295329132a2918291a0915261952163215321a0219021602150212190912092103210a1962196b28361929162a2919461926152613261
private theorem box27928_3_gram30_checked : box27928_3_gram30.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram24_right = true :=
  Tree.checkToFrom_close_eq box27928_3_gram30_run (by decide +kernel)

def box27928_3_gram24 : Tree 12 := .split 4 0x6192a16282912190 1 6 (117975497657187) box27928_3_gram25 box27928_3_gram30
private theorem box27928_3_gram24_checked : box27928_3_gram24.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram23_left = true :=
  Tree.checkToFrom_split_eq box27928_3_gram24_run box27928_3_gram24_left_eq box27928_3_gram24_right_eq box27928_3_gram25_checked box27928_3_gram30_checked

private def box27928_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram23_right.bind (run row27928Orientation.signs 5 0x92102196916290312190))).map Grid.toRows)
private def box27928_3_gram31_run0 : Option (Grid 12) := box27928_3_gram31_run0Rows.map Grid.ofRows
private theorem box27928_3_gram31_run0_eq : (box27928_3_gram23_right.bind (run row27928Orientation.signs 5 0x92102196916290312190)) = box27928_3_gram31_run0 := by decide +kernel

private theorem box27928_3_gram31_run : box27928_3_gram23_right.bind (run row27928Orientation.signs 5 0x92102196916290312190) = box27928_3_gram31_run0 :=
  box27928_3_gram31_run0_eq

def box27928_3_gram31 : Tree 12 := .close 5 0x92102196916290312190
private theorem box27928_3_gram31_checked : box27928_3_gram31.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram23_right = true :=
  Tree.checkToFrom_close_eq box27928_3_gram31_run (by decide +kernel)

def box27928_3_gram23 : Tree 12 := .split 4 0x9162219091622190 1 9 (59816600478386) box27928_3_gram24 box27928_3_gram31
theorem box27928_3_gram23_checked : box27928_3_gram23.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box27928_3_gram23_run box27928_3_gram23_left_eq box27928_3_gram23_right_eq box27928_3_gram24_checked box27928_3_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
