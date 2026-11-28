module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box10.Bounds

/-! # Gram checks for row 27928 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27928_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram2_right.bind (run row27928Orientation.signs 1 0x9031))).map Grid.toRows)
private def box27928_10_gram20_run0 : Option (Grid 12) := box27928_10_gram20_run0Rows.map Grid.ofRows
private theorem box27928_10_gram20_run0_eq : (box27928_10_gram2_right.bind (run row27928Orientation.signs 1 0x9031)) = box27928_10_gram20_run0 := by decide +kernel

private theorem box27928_10_gram20_run : box27928_10_gram2_right.bind (run row27928Orientation.signs 1 0x9031) = box27928_10_gram20_run0 :=
  box27928_10_gram20_run0_eq

private def box27928_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram20_run0 0 0 1 6 (59208413361296) false).map Grid.toRows)
private def box27928_10_gram20_left : Option (Grid 12) := box27928_10_gram20_leftRows.map Grid.ofRows
private theorem box27928_10_gram20_left_eq : splitChild? row27928Orientation.signs box27928_10_gram20_run0 0 0 1 6 (59208413361296) false = box27928_10_gram20_left := by decide +kernel

private def box27928_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram20_run0 0 0 1 6 (59208413361296) true).map Grid.toRows)
private def box27928_10_gram20_right : Option (Grid 12) := box27928_10_gram20_rightRows.map Grid.ofRows
private theorem box27928_10_gram20_right_eq : splitChild? row27928Orientation.signs box27928_10_gram20_run0 0 0 1 6 (59208413361296) true = box27928_10_gram20_right := by decide +kernel

private theorem box27928_10_gram21_run : box27928_10_gram20_left.bind (run row27928Orientation.signs 0 0x0) = box27928_10_gram20_left :=
  run_from_zero row27928Orientation.signs 0 box27928_10_gram20_left

private def box27928_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram20_left 0 0 1 9 (93864307418536) false).map Grid.toRows)
private def box27928_10_gram21_left : Option (Grid 12) := box27928_10_gram21_leftRows.map Grid.ofRows
private theorem box27928_10_gram21_left_eq : splitChild? row27928Orientation.signs box27928_10_gram20_left 0 0 1 9 (93864307418536) false = box27928_10_gram21_left := by decide +kernel

private def box27928_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram20_left 0 0 1 9 (93864307418536) true).map Grid.toRows)
private def box27928_10_gram21_right : Option (Grid 12) := box27928_10_gram21_rightRows.map Grid.ofRows
private theorem box27928_10_gram21_right_eq : splitChild? row27928Orientation.signs box27928_10_gram20_left 0 0 1 9 (93864307418536) true = box27928_10_gram21_right := by decide +kernel

private def box27928_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram21_left.bind (run row27928Orientation.signs 17 0x8493439194a094a1a091a08185312190a196a0968193b08380916091903160212190))).map Grid.toRows)
private def box27928_10_gram22_run0 : Option (Grid 12) := box27928_10_gram22_run0Rows.map Grid.ofRows
private theorem box27928_10_gram22_run0_eq : (box27928_10_gram21_left.bind (run row27928Orientation.signs 17 0x8493439194a094a1a091a08185312190a196a0968193b08380916091903160212190)) = box27928_10_gram22_run0 := by decide +kernel

private theorem box27928_10_gram22_run : box27928_10_gram21_left.bind (run row27928Orientation.signs 17 0x8493439194a094a1a091a08185312190a196a0968193b08380916091903160212190) = box27928_10_gram22_run0 :=
  box27928_10_gram22_run0_eq

private def box27928_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram22_run0 0 0 1 6 (41807066112773) false).map Grid.toRows)
private def box27928_10_gram22_left : Option (Grid 12) := box27928_10_gram22_leftRows.map Grid.ofRows
private theorem box27928_10_gram22_left_eq : splitChild? row27928Orientation.signs box27928_10_gram22_run0 0 0 1 6 (41807066112773) false = box27928_10_gram22_left := by decide +kernel

private def box27928_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram22_run0 0 0 1 6 (41807066112773) true).map Grid.toRows)
private def box27928_10_gram22_right : Option (Grid 12) := box27928_10_gram22_rightRows.map Grid.ofRows
private theorem box27928_10_gram22_right_eq : splitChild? row27928Orientation.signs box27928_10_gram22_run0 0 0 1 6 (41807066112773) true = box27928_10_gram22_right := by decide +kernel

private def box27928_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram22_left.bind (run row27928Orientation.signs 32 0x827487646492847276428491649142909240942042b7b283b49042903210b398b065b98332914091602194a0b398b986b685b983b653a09140918561536182615061603194a02190b398a196b986b653a06286916391a291609140915361926163516021))).map Grid.toRows)
private def box27928_10_gram23_run0 : Option (Grid 12) := box27928_10_gram23_run0Rows.map Grid.ofRows
private theorem box27928_10_gram23_run0_eq : (box27928_10_gram22_left.bind (run row27928Orientation.signs 32 0x827487646492847276428491649142909240942042b7b283b49042903210b398b065b98332914091602194a0b398b986b685b983b653a09140918561536182615061603194a02190b398a196b986b653a06286916391a291609140915361926163516021)) = box27928_10_gram23_run0 := by decide +kernel

private def box27928_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram23_run0.bind (run row27928Orientation.signs 18 0x827487646492847276428491649142909240942042b7b283b49042903210b398b065b983))).map Grid.toRows)
private def box27928_10_gram23_run32 : Option (Grid 12) := box27928_10_gram23_run32Rows.map Grid.ofRows
private theorem box27928_10_gram23_run32_eq : (box27928_10_gram23_run0.bind (run row27928Orientation.signs 18 0x827487646492847276428491649142909240942042b7b283b49042903210b398b065b983)) = box27928_10_gram23_run32 := by decide +kernel

private theorem box27928_10_gram23_run : box27928_10_gram22_left.bind (run row27928Orientation.signs 50 0x827487646492847276428491649142909240942042b7b283b49042903210b398b065b98332914091602194a0b398b986b685b983b653a09140918561536182615061603194a02190b398a196b986b653a06286916391a291609140915361926163516021) = box27928_10_gram23_run32 :=
  run_from_eq row27928Orientation.signs 32 18 0x827487646492847276428491649142909240942042b7b283b49042903210b398b065b98332914091602194a0b398b986b685b983b653a09140918561536182615061603194a02190b398a196b986b653a06286916391a291609140915361926163516021 box27928_10_gram23_run0_eq (box27928_10_gram23_run32_eq)

def box27928_10_gram23 : Tree 12 := .close 50 0x827487646492847276428491649142909240942042b7b283b49042903210b398b065b98332914091602194a0b398b986b685b983b653a09140918561536182615061603194a02190b398a196b986b653a06286916391a291609140915361926163516021
private theorem box27928_10_gram23_checked : box27928_10_gram23.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box27928_10_gram23_run (by decide +kernel)

private def box27928_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram22_right.bind (run row27928Orientation.signs 10 0xa296926194a07320a062a291329140916031a196))).map Grid.toRows)
private def box27928_10_gram24_run0 : Option (Grid 12) := box27928_10_gram24_run0Rows.map Grid.ofRows
private theorem box27928_10_gram24_run0_eq : (box27928_10_gram22_right.bind (run row27928Orientation.signs 10 0xa296926194a07320a062a291329140916031a196)) = box27928_10_gram24_run0 := by decide +kernel

private theorem box27928_10_gram24_run : box27928_10_gram22_right.bind (run row27928Orientation.signs 10 0xa296926194a07320a062a291329140916031a196) = box27928_10_gram24_run0 :=
  box27928_10_gram24_run0_eq

private def box27928_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram24_run0 0 0 1 9 (82986619582170) false).map Grid.toRows)
private def box27928_10_gram24_left : Option (Grid 12) := box27928_10_gram24_leftRows.map Grid.ofRows
private theorem box27928_10_gram24_left_eq : splitChild? row27928Orientation.signs box27928_10_gram24_run0 0 0 1 9 (82986619582170) false = box27928_10_gram24_left := by decide +kernel

private def box27928_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram24_run0 0 0 1 9 (82986619582170) true).map Grid.toRows)
private def box27928_10_gram24_right : Option (Grid 12) := box27928_10_gram24_rightRows.map Grid.ofRows
private theorem box27928_10_gram24_right_eq : splitChild? row27928Orientation.signs box27928_10_gram24_run0 0 0 1 9 (82986619582170) true = box27928_10_gram24_right := by decide +kernel

private def box27928_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram24_left.bind (run row27928Orientation.signs 32 0x827484728742873284914291826194a02190736473828472764286916491439142913291a091409192618261734194a0219071403210a196819370828691639143918291a091409190312190))).map Grid.toRows)
private def box27928_10_gram25_run0 : Option (Grid 12) := box27928_10_gram25_run0Rows.map Grid.ofRows
private theorem box27928_10_gram25_run0_eq : (box27928_10_gram24_left.bind (run row27928Orientation.signs 32 0x827484728742873284914291826194a02190736473828472764286916491439142913291a091409192618261734194a0219071403210a196819370828691639143918291a091409190312190)) = box27928_10_gram25_run0 := by decide +kernel

private def box27928_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram25_run0.bind (run row27928Orientation.signs 6 0x827484728742873284914291))).map Grid.toRows)
private def box27928_10_gram25_run32 : Option (Grid 12) := box27928_10_gram25_run32Rows.map Grid.ofRows
private theorem box27928_10_gram25_run32_eq : (box27928_10_gram25_run0.bind (run row27928Orientation.signs 6 0x827484728742873284914291)) = box27928_10_gram25_run32 := by decide +kernel

private theorem box27928_10_gram25_run : box27928_10_gram24_left.bind (run row27928Orientation.signs 38 0x827484728742873284914291826194a02190736473828472764286916491439142913291a091409192618261734194a0219071403210a196819370828691639143918291a091409190312190) = box27928_10_gram25_run32 :=
  run_from_eq row27928Orientation.signs 32 6 0x827484728742873284914291826194a02190736473828472764286916491439142913291a091409192618261734194a0219071403210a196819370828691639143918291a091409190312190 box27928_10_gram25_run0_eq (box27928_10_gram25_run32_eq)

def box27928_10_gram25 : Tree 12 := .close 38 0x827484728742873284914291826194a02190736473828472764286916491439142913291a091409192618261734194a0219071403210a196819370828691639143918291a091409190312190
private theorem box27928_10_gram25_checked : box27928_10_gram25.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box27928_10_gram25_run (by decide +kernel)

private def box27928_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram24_right.bind (run row27928Orientation.signs 32 0x428782748472874287328491829142919261826194a021903210736473828472a0627642869164914391829142913291a091926194a02190a296a1968193a06263916091409192619031))).map Grid.toRows)
private def box27928_10_gram26_run0 : Option (Grid 12) := box27928_10_gram26_run0Rows.map Grid.ofRows
private theorem box27928_10_gram26_run0_eq : (box27928_10_gram24_right.bind (run row27928Orientation.signs 32 0x428782748472874287328491829142919261826194a021903210736473828472a0627642869164914391829142913291a091926194a02190a296a1968193a06263916091409192619031)) = box27928_10_gram26_run0 := by decide +kernel

private def box27928_10_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram26_run0.bind (run row27928Orientation.signs 5 0x42878274847287428732))).map Grid.toRows)
private def box27928_10_gram26_run32 : Option (Grid 12) := box27928_10_gram26_run32Rows.map Grid.ofRows
private theorem box27928_10_gram26_run32_eq : (box27928_10_gram26_run0.bind (run row27928Orientation.signs 5 0x42878274847287428732)) = box27928_10_gram26_run32 := by decide +kernel

private theorem box27928_10_gram26_run : box27928_10_gram24_right.bind (run row27928Orientation.signs 37 0x428782748472874287328491829142919261826194a021903210736473828472a0627642869164914391829142913291a091926194a02190a296a1968193a06263916091409192619031) = box27928_10_gram26_run32 :=
  run_from_eq row27928Orientation.signs 32 5 0x428782748472874287328491829142919261826194a021903210736473828472a0627642869164914391829142913291a091926194a02190a296a1968193a06263916091409192619031 box27928_10_gram26_run0_eq (box27928_10_gram26_run32_eq)

def box27928_10_gram26 : Tree 12 := .close 37 0x428782748472874287328491829142919261826194a021903210736473828472a0627642869164914391829142913291a091926194a02190a296a1968193a06263916091409192619031
private theorem box27928_10_gram26_checked : box27928_10_gram26.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box27928_10_gram26_run (by decide +kernel)

def box27928_10_gram24 : Tree 12 := .split 10 0xa296926194a07320a062a291329140916031a196 1 9 (82986619582170) box27928_10_gram25 box27928_10_gram26
private theorem box27928_10_gram24_checked : box27928_10_gram24.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box27928_10_gram24_run box27928_10_gram24_left_eq box27928_10_gram24_right_eq box27928_10_gram25_checked box27928_10_gram26_checked

def box27928_10_gram22 : Tree 12 := .split 17 0x8493439194a094a1a091a08185312190a196a0968193b08380916091903160212190 1 6 (41807066112773) box27928_10_gram23 box27928_10_gram24
private theorem box27928_10_gram22_checked : box27928_10_gram22.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box27928_10_gram22_run box27928_10_gram22_left_eq box27928_10_gram22_right_eq box27928_10_gram23_checked box27928_10_gram24_checked

private def box27928_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram21_right.bind (run row27928Orientation.signs 11 0xa091a0812190a196a096819380916091903160212190))).map Grid.toRows)
private def box27928_10_gram27_run0 : Option (Grid 12) := box27928_10_gram27_run0Rows.map Grid.ofRows
private theorem box27928_10_gram27_run0_eq : (box27928_10_gram21_right.bind (run row27928Orientation.signs 11 0xa091a0812190a196a096819380916091903160212190)) = box27928_10_gram27_run0 := by decide +kernel

private theorem box27928_10_gram27_run : box27928_10_gram21_right.bind (run row27928Orientation.signs 11 0xa091a0812190a196a096819380916091903160212190) = box27928_10_gram27_run0 :=
  box27928_10_gram27_run0_eq

private def box27928_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram27_run0 0 0 1 6 (41807066112773) false).map Grid.toRows)
private def box27928_10_gram27_left : Option (Grid 12) := box27928_10_gram27_leftRows.map Grid.ofRows
private theorem box27928_10_gram27_left_eq : splitChild? row27928Orientation.signs box27928_10_gram27_run0 0 0 1 6 (41807066112773) false = box27928_10_gram27_left := by decide +kernel

private def box27928_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram27_run0 0 0 1 6 (41807066112773) true).map Grid.toRows)
private def box27928_10_gram27_right : Option (Grid 12) := box27928_10_gram27_rightRows.map Grid.ofRows
private theorem box27928_10_gram27_right_eq : splitChild? row27928Orientation.signs box27928_10_gram27_run0 0 0 1 6 (41807066112773) true = box27928_10_gram27_right := by decide +kernel

private def box27928_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram27_left.bind (run row27928Orientation.signs 11 0x6351619363a9a396a391a196a3868693869163916351))).map Grid.toRows)
private def box27928_10_gram28_run0 : Option (Grid 12) := box27928_10_gram28_run0Rows.map Grid.ofRows
private theorem box27928_10_gram28_run0_eq : (box27928_10_gram27_left.bind (run row27928Orientation.signs 11 0x6351619363a9a396a391a196a3868693869163916351)) = box27928_10_gram28_run0 := by decide +kernel

private theorem box27928_10_gram28_run : box27928_10_gram27_left.bind (run row27928Orientation.signs 11 0x6351619363a9a396a391a196a3868693869163916351) = box27928_10_gram28_run0 :=
  box27928_10_gram28_run0_eq

def box27928_10_gram28 : Tree 12 := .close 11 0x6351619363a9a396a391a196a3868693869163916351
private theorem box27928_10_gram28_checked : box27928_10_gram28.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box27928_10_gram28_run (by decide +kernel)

private def box27928_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram27_right.bind (run row27928Orientation.signs 19 0x94a0732032108493a062439132914091603194a0a296a196a06286916391a291926152616031))).map Grid.toRows)
private def box27928_10_gram29_run0 : Option (Grid 12) := box27928_10_gram29_run0Rows.map Grid.ofRows
private theorem box27928_10_gram29_run0_eq : (box27928_10_gram27_right.bind (run row27928Orientation.signs 19 0x94a0732032108493a062439132914091603194a0a296a196a06286916391a291926152616031)) = box27928_10_gram29_run0 := by decide +kernel

private theorem box27928_10_gram29_run : box27928_10_gram27_right.bind (run row27928Orientation.signs 19 0x94a0732032108493a062439132914091603194a0a296a196a06286916391a291926152616031) = box27928_10_gram29_run0 :=
  box27928_10_gram29_run0_eq

private def box27928_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram29_run0 0 0 1 9 (104741995254902) false).map Grid.toRows)
private def box27928_10_gram29_left : Option (Grid 12) := box27928_10_gram29_leftRows.map Grid.ofRows
private theorem box27928_10_gram29_left_eq : splitChild? row27928Orientation.signs box27928_10_gram29_run0 0 0 1 9 (104741995254902) false = box27928_10_gram29_left := by decide +kernel

private def box27928_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram29_run0 0 0 1 9 (104741995254902) true).map Grid.toRows)
private def box27928_10_gram29_right : Option (Grid 12) := box27928_10_gram29_rightRows.map Grid.ofRows
private theorem box27928_10_gram29_right_eq : splitChild? row27928Orientation.signs box27928_10_gram29_run0 0 0 1 9 (104741995254902) true = box27928_10_gram29_right := by decide +kernel

private def box27928_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram29_left.bind (run row27928Orientation.signs 32 0x842084b742878274b482847287428732849182914291329180914091846192618261b25194a0b4902190321073648193b983b083b3827382b182b082a06276428691649163914391829142913291a09180916091409192618261b25190312190))).map Grid.toRows)
private def box27928_10_gram30_run0 : Option (Grid 12) := box27928_10_gram30_run0Rows.map Grid.ofRows
private theorem box27928_10_gram30_run0_eq : (box27928_10_gram29_left.bind (run row27928Orientation.signs 32 0x842084b742878274b482847287428732849182914291329180914091846192618261b25194a0b4902190321073648193b983b083b3827382b182b082a06276428691649163914391829142913291a09180916091409192618261b25190312190)) = box27928_10_gram30_run0 := by decide +kernel

private def box27928_10_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram30_run0.bind (run row27928Orientation.signs 16 0x842084b742878274b48284728742873284918291429132918091409184619261))).map Grid.toRows)
private def box27928_10_gram30_run32 : Option (Grid 12) := box27928_10_gram30_run32Rows.map Grid.ofRows
private theorem box27928_10_gram30_run32_eq : (box27928_10_gram30_run0.bind (run row27928Orientation.signs 16 0x842084b742878274b48284728742873284918291429132918091409184619261)) = box27928_10_gram30_run32 := by decide +kernel

private theorem box27928_10_gram30_run : box27928_10_gram29_left.bind (run row27928Orientation.signs 48 0x842084b742878274b482847287428732849182914291329180914091846192618261b25194a0b4902190321073648193b983b083b3827382b182b082a06276428691649163914391829142913291a09180916091409192618261b25190312190) = box27928_10_gram30_run32 :=
  run_from_eq row27928Orientation.signs 32 16 0x842084b742878274b482847287428732849182914291329180914091846192618261b25194a0b4902190321073648193b983b083b3827382b182b082a06276428691649163914391829142913291a09180916091409192618261b25190312190 box27928_10_gram30_run0_eq (box27928_10_gram30_run32_eq)

def box27928_10_gram30 : Tree 12 := .close 48 0x842084b742878274b482847287428732849182914291329180914091846192618261b25194a0b4902190321073648193b983b083b3827382b182b082a06276428691649163914391829142913291a09180916091409192618261b25190312190
private theorem box27928_10_gram30_checked : box27928_10_gram30.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box27928_10_gram30_run (by decide +kernel)

private def box27928_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram29_right.bind (run row27928Orientation.signs 24 0x9420428787328491829142913291926194a0213032107364819373827642649143918291429132914091946190312190))).map Grid.toRows)
private def box27928_10_gram31_run0 : Option (Grid 12) := box27928_10_gram31_run0Rows.map Grid.ofRows
private theorem box27928_10_gram31_run0_eq : (box27928_10_gram29_right.bind (run row27928Orientation.signs 24 0x9420428787328491829142913291926194a0213032107364819373827642649143918291429132914091946190312190)) = box27928_10_gram31_run0 := by decide +kernel

private theorem box27928_10_gram31_run : box27928_10_gram29_right.bind (run row27928Orientation.signs 24 0x9420428787328491829142913291926194a0213032107364819373827642649143918291429132914091946190312190) = box27928_10_gram31_run0 :=
  box27928_10_gram31_run0_eq

def box27928_10_gram31 : Tree 12 := .close 24 0x9420428787328491829142913291926194a0213032107364819373827642649143918291429132914091946190312190
private theorem box27928_10_gram31_checked : box27928_10_gram31.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box27928_10_gram31_run (by decide +kernel)

def box27928_10_gram29 : Tree 12 := .split 19 0x94a0732032108493a062439132914091603194a0a296a196a06286916391a291926152616031 1 9 (104741995254902) box27928_10_gram30 box27928_10_gram31
private theorem box27928_10_gram29_checked : box27928_10_gram29.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram27_right = true :=
  Tree.checkToFrom_split_eq box27928_10_gram29_run box27928_10_gram29_left_eq box27928_10_gram29_right_eq box27928_10_gram30_checked box27928_10_gram31_checked

def box27928_10_gram27 : Tree 12 := .split 11 0xa091a0812190a196a096819380916091903160212190 1 6 (41807066112773) box27928_10_gram28 box27928_10_gram29
private theorem box27928_10_gram27_checked : box27928_10_gram27.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box27928_10_gram27_run box27928_10_gram27_left_eq box27928_10_gram27_right_eq box27928_10_gram28_checked box27928_10_gram29_checked

def box27928_10_gram21 : Tree 12 := .split 0 0x0 1 9 (93864307418536) box27928_10_gram22 box27928_10_gram27
private theorem box27928_10_gram21_checked : box27928_10_gram21.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box27928_10_gram21_run box27928_10_gram21_left_eq box27928_10_gram21_right_eq box27928_10_gram22_checked box27928_10_gram27_checked

private def box27928_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram20_right.bind (run row27928Orientation.signs 2 0xa1966031))).map Grid.toRows)
private def box27928_10_gram32_run0 : Option (Grid 12) := box27928_10_gram32_run0Rows.map Grid.ofRows
private theorem box27928_10_gram32_run0_eq : (box27928_10_gram20_right.bind (run row27928Orientation.signs 2 0xa1966031)) = box27928_10_gram32_run0 := by decide +kernel

private theorem box27928_10_gram32_run : box27928_10_gram20_right.bind (run row27928Orientation.signs 2 0xa1966031) = box27928_10_gram32_run0 :=
  box27928_10_gram32_run0_eq

private def box27928_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram32_run0 0 0 1 9 (93864307418536) false).map Grid.toRows)
private def box27928_10_gram32_left : Option (Grid 12) := box27928_10_gram32_leftRows.map Grid.ofRows
private theorem box27928_10_gram32_left_eq : splitChild? row27928Orientation.signs box27928_10_gram32_run0 0 0 1 9 (93864307418536) false = box27928_10_gram32_left := by decide +kernel

private def box27928_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram32_run0 0 0 1 9 (93864307418536) true).map Grid.toRows)
private def box27928_10_gram32_right : Option (Grid 12) := box27928_10_gram32_rightRows.map Grid.ofRows
private theorem box27928_10_gram32_right_eq : splitChild? row27928Orientation.signs box27928_10_gram32_run0 0 0 1 9 (93864307418536) true = box27928_10_gram32_right := by decide +kernel

private def box27928_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram32_left.bind (run row27928Orientation.signs 17 0x84934391409194a0a062a091a081a296a1968193a062a29180916091926190312190))).map Grid.toRows)
private def box27928_10_gram33_run0 : Option (Grid 12) := box27928_10_gram33_run0Rows.map Grid.ofRows
private theorem box27928_10_gram33_run0_eq : (box27928_10_gram32_left.bind (run row27928Orientation.signs 17 0x84934391409194a0a062a091a081a296a1968193a062a29180916091926190312190)) = box27928_10_gram33_run0 := by decide +kernel

private theorem box27928_10_gram33_run : box27928_10_gram32_left.bind (run row27928Orientation.signs 17 0x84934391409194a0a062a091a081a296a1968193a062a29180916091926190312190) = box27928_10_gram33_run0 :=
  box27928_10_gram33_run0_eq

private def box27928_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram33_run0 0 0 1 6 (76609760609819) false).map Grid.toRows)
private def box27928_10_gram33_left : Option (Grid 12) := box27928_10_gram33_leftRows.map Grid.ofRows
private theorem box27928_10_gram33_left_eq : splitChild? row27928Orientation.signs box27928_10_gram33_run0 0 0 1 6 (76609760609819) false = box27928_10_gram33_left := by decide +kernel

private def box27928_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram33_run0 0 0 1 6 (76609760609819) true).map Grid.toRows)
private def box27928_10_gram33_right : Option (Grid 12) := box27928_10_gram33_rightRows.map Grid.ofRows
private theorem box27928_10_gram33_right_eq : splitChild? row27928Orientation.signs box27928_10_gram33_run0 0 0 1 6 (76609760609819) true = box27928_10_gram33_right := by decide +kernel

private def box27928_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram33_left.bind (run row27928Orientation.signs 20 0x94a0a062409194a0a29673a4a062a39143914091926194a02190a296a196a0626091436192616031))).map Grid.toRows)
private def box27928_10_gram34_run0 : Option (Grid 12) := box27928_10_gram34_run0Rows.map Grid.ofRows
private theorem box27928_10_gram34_run0_eq : (box27928_10_gram33_left.bind (run row27928Orientation.signs 20 0x94a0a062409194a0a29673a4a062a39143914091926194a02190a296a196a0626091436192616031)) = box27928_10_gram34_run0 := by decide +kernel

private theorem box27928_10_gram34_run : box27928_10_gram33_left.bind (run row27928Orientation.signs 20 0x94a0a062409194a0a29673a4a062a39143914091926194a02190a296a196a0626091436192616031) = box27928_10_gram34_run0 :=
  box27928_10_gram34_run0_eq

private def box27928_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram34_run0 0 0 1 9 (82986619582170) false).map Grid.toRows)
private def box27928_10_gram34_left : Option (Grid 12) := box27928_10_gram34_leftRows.map Grid.ofRows
private theorem box27928_10_gram34_left_eq : splitChild? row27928Orientation.signs box27928_10_gram34_run0 0 0 1 9 (82986619582170) false = box27928_10_gram34_left := by decide +kernel

private def box27928_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram34_run0 0 0 1 9 (82986619582170) true).map Grid.toRows)
private def box27928_10_gram34_right : Option (Grid 12) := box27928_10_gram34_rightRows.map Grid.ofRows
private theorem box27928_10_gram34_right_eq : splitChild? row27928Orientation.signs box27928_10_gram34_run0 0 0 1 9 (82986619582170) true = box27928_10_gram34_right := by decide +kernel

private def box27928_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram34_left.bind (run row27928Orientation.signs 24 0x827484728742873284918291429132919261326194a021907364819376426491639143914291a0914091926190312190))).map Grid.toRows)
private def box27928_10_gram35_run0 : Option (Grid 12) := box27928_10_gram35_run0Rows.map Grid.ofRows
private theorem box27928_10_gram35_run0_eq : (box27928_10_gram34_left.bind (run row27928Orientation.signs 24 0x827484728742873284918291429132919261326194a021907364819376426491639143914291a0914091926190312190)) = box27928_10_gram35_run0 := by decide +kernel

private theorem box27928_10_gram35_run : box27928_10_gram34_left.bind (run row27928Orientation.signs 24 0x827484728742873284918291429132919261326194a021907364819376426491639143914291a0914091926190312190) = box27928_10_gram35_run0 :=
  box27928_10_gram35_run0_eq

def box27928_10_gram35 : Tree 12 := .close 24 0x827484728742873284918291429132919261326194a021907364819376426491639143914291a0914091926190312190
private theorem box27928_10_gram35_checked : box27928_10_gram35.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box27928_10_gram35_run (by decide +kernel)

private def box27928_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram34_right.bind (run row27928Orientation.signs 32 0x817487647164716371828472873276328491649182914291329192613261862194a02190736481937382a0627642649163914391829142913291a0916091409194619261326190312190))).map Grid.toRows)
private def box27928_10_gram36_run0 : Option (Grid 12) := box27928_10_gram36_run0Rows.map Grid.ofRows
private theorem box27928_10_gram36_run0_eq : (box27928_10_gram34_right.bind (run row27928Orientation.signs 32 0x817487647164716371828472873276328491649182914291329192613261862194a02190736481937382a0627642649163914391829142913291a0916091409194619261326190312190)) = box27928_10_gram36_run0 := by decide +kernel

private def box27928_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram36_run0.bind (run row27928Orientation.signs 5 0x81748764716471637182))).map Grid.toRows)
private def box27928_10_gram36_run32 : Option (Grid 12) := box27928_10_gram36_run32Rows.map Grid.ofRows
private theorem box27928_10_gram36_run32_eq : (box27928_10_gram36_run0.bind (run row27928Orientation.signs 5 0x81748764716471637182)) = box27928_10_gram36_run32 := by decide +kernel

private theorem box27928_10_gram36_run : box27928_10_gram34_right.bind (run row27928Orientation.signs 37 0x817487647164716371828472873276328491649182914291329192613261862194a02190736481937382a0627642649163914391829142913291a0916091409194619261326190312190) = box27928_10_gram36_run32 :=
  run_from_eq row27928Orientation.signs 32 5 0x817487647164716371828472873276328491649182914291329192613261862194a02190736481937382a0627642649163914391829142913291a0916091409194619261326190312190 box27928_10_gram36_run0_eq (box27928_10_gram36_run32_eq)

def box27928_10_gram36 : Tree 12 := .close 37 0x817487647164716371828472873276328491649182914291329192613261862194a02190736481937382a0627642649163914391829142913291a0916091409194619261326190312190
private theorem box27928_10_gram36_checked : box27928_10_gram36.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box27928_10_gram36_run (by decide +kernel)

def box27928_10_gram34 : Tree 12 := .split 20 0x94a0a062409194a0a29673a4a062a39143914091926194a02190a296a196a0626091436192616031 1 9 (82986619582170) box27928_10_gram35 box27928_10_gram36
private theorem box27928_10_gram34_checked : box27928_10_gram34.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram33_left = true :=
  Tree.checkToFrom_split_eq box27928_10_gram34_run box27928_10_gram34_left_eq box27928_10_gram34_right_eq box27928_10_gram35_checked box27928_10_gram36_checked

private def box27928_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram33_right.bind (run row27928Orientation.signs 2 0x91202196))).map Grid.toRows)
private def box27928_10_gram37_run0 : Option (Grid 12) := box27928_10_gram37_run0Rows.map Grid.ofRows
private theorem box27928_10_gram37_run0_eq : (box27928_10_gram33_right.bind (run row27928Orientation.signs 2 0x91202196)) = box27928_10_gram37_run0 := by decide +kernel

private theorem box27928_10_gram37_run : box27928_10_gram33_right.bind (run row27928Orientation.signs 2 0x91202196) = box27928_10_gram37_run0 :=
  box27928_10_gram37_run0_eq

def box27928_10_gram37 : Tree 12 := .close 2 0x91202196
private theorem box27928_10_gram37_checked : box27928_10_gram37.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram33_right = true :=
  Tree.checkToFrom_close_eq box27928_10_gram37_run (by decide +kernel)

def box27928_10_gram33 : Tree 12 := .split 17 0x84934391409194a0a062a091a081a296a1968193a062a29180916091926190312190 1 6 (76609760609819) box27928_10_gram34 box27928_10_gram37
private theorem box27928_10_gram33_checked : box27928_10_gram33.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram32_left = true :=
  Tree.checkToFrom_split_eq box27928_10_gram33_run box27928_10_gram33_left_eq box27928_10_gram33_right_eq box27928_10_gram34_checked box27928_10_gram37_checked

private def box27928_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram32_right.bind (run row27928Orientation.signs 5 0x91209210219690312190))).map Grid.toRows)
private def box27928_10_gram38_run0 : Option (Grid 12) := box27928_10_gram38_run0Rows.map Grid.ofRows
private theorem box27928_10_gram38_run0_eq : (box27928_10_gram32_right.bind (run row27928Orientation.signs 5 0x91209210219690312190)) = box27928_10_gram38_run0 := by decide +kernel

private theorem box27928_10_gram38_run : box27928_10_gram32_right.bind (run row27928Orientation.signs 5 0x91209210219690312190) = box27928_10_gram38_run0 :=
  box27928_10_gram38_run0_eq

def box27928_10_gram38 : Tree 12 := .close 5 0x91209210219690312190
private theorem box27928_10_gram38_checked : box27928_10_gram38.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box27928_10_gram38_run (by decide +kernel)

def box27928_10_gram32 : Tree 12 := .split 2 0xa1966031 1 9 (93864307418536) box27928_10_gram33 box27928_10_gram38
private theorem box27928_10_gram32_checked : box27928_10_gram32.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box27928_10_gram32_run box27928_10_gram32_left_eq box27928_10_gram32_right_eq box27928_10_gram33_checked box27928_10_gram38_checked

def box27928_10_gram20 : Tree 12 := .split 1 0x9031 1 6 (59208413361296) box27928_10_gram21 box27928_10_gram32
theorem box27928_10_gram20_checked : box27928_10_gram20.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27928_10_gram20_run box27928_10_gram20_left_eq box27928_10_gram20_right_eq box27928_10_gram21_checked box27928_10_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
