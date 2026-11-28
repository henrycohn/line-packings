module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box12.Bounds

/-! # Gram checks for row 27928 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27928_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram2_right.bind (run row27928Orientation.signs 2 0x81939031))).map Grid.toRows)
private def box27928_12_gram22_run0 : Option (Grid 12) := box27928_12_gram22_run0Rows.map Grid.ofRows
private theorem box27928_12_gram22_run0_eq : (box27928_12_gram2_right.bind (run row27928Orientation.signs 2 0x81939031)) = box27928_12_gram22_run0 := by decide +kernel

private theorem box27928_12_gram22_run : box27928_12_gram2_right.bind (run row27928Orientation.signs 2 0x81939031) = box27928_12_gram22_run0 :=
  box27928_12_gram22_run0_eq

private def box27928_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram22_run0 0 0 1 6 (61272434490606) false).map Grid.toRows)
private def box27928_12_gram22_left : Option (Grid 12) := box27928_12_gram22_leftRows.map Grid.ofRows
private theorem box27928_12_gram22_left_eq : splitChild? row27928Orientation.signs box27928_12_gram22_run0 0 0 1 6 (61272434490606) false = box27928_12_gram22_left := by decide +kernel

private def box27928_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram22_run0 0 0 1 6 (61272434490606) true).map Grid.toRows)
private def box27928_12_gram22_right : Option (Grid 12) := box27928_12_gram22_rightRows.map Grid.ofRows
private theorem box27928_12_gram22_right_eq : splitChild? row27928Orientation.signs box27928_12_gram22_run0 0 0 1 6 (61272434490606) true = box27928_12_gram22_right := by decide +kernel

private def box27928_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram22_left.bind (run row27928Orientation.signs 1 0x6031))).map Grid.toRows)
private def box27928_12_gram23_run0 : Option (Grid 12) := box27928_12_gram23_run0Rows.map Grid.ofRows
private theorem box27928_12_gram23_run0_eq : (box27928_12_gram22_left.bind (run row27928Orientation.signs 1 0x6031)) = box27928_12_gram23_run0 := by decide +kernel

private theorem box27928_12_gram23_run : box27928_12_gram22_left.bind (run row27928Orientation.signs 1 0x6031) = box27928_12_gram23_run0 :=
  box27928_12_gram23_run0_eq

private def box27928_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram23_run0 0 0 1 9 (94476563813772) false).map Grid.toRows)
private def box27928_12_gram23_left : Option (Grid 12) := box27928_12_gram23_leftRows.map Grid.ofRows
private theorem box27928_12_gram23_left_eq : splitChild? row27928Orientation.signs box27928_12_gram23_run0 0 0 1 9 (94476563813772) false = box27928_12_gram23_left := by decide +kernel

private def box27928_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram23_run0 0 0 1 9 (94476563813772) true).map Grid.toRows)
private def box27928_12_gram23_right : Option (Grid 12) := box27928_12_gram23_rightRows.map Grid.ofRows
private theorem box27928_12_gram23_right_eq : splitChild? row27928Orientation.signs box27928_12_gram23_run0 0 0 1 9 (94476563813772) true = box27928_12_gram23_right := by decide +kernel

private def box27928_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram23_left.bind (run row27928Orientation.signs 10 0x94a1a091a0812190a196a0968193b08380919031))).map Grid.toRows)
private def box27928_12_gram24_run0 : Option (Grid 12) := box27928_12_gram24_run0Rows.map Grid.ofRows
private theorem box27928_12_gram24_run0_eq : (box27928_12_gram23_left.bind (run row27928Orientation.signs 10 0x94a1a091a0812190a196a0968193b08380919031)) = box27928_12_gram24_run0 := by decide +kernel

private theorem box27928_12_gram24_run : box27928_12_gram23_left.bind (run row27928Orientation.signs 10 0x94a1a091a0812190a196a0968193b08380919031) = box27928_12_gram24_run0 :=
  box27928_12_gram24_run0_eq

private def box27928_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram24_run0 0 0 1 6 (43930297987532) false).map Grid.toRows)
private def box27928_12_gram24_left : Option (Grid 12) := box27928_12_gram24_leftRows.map Grid.ofRows
private theorem box27928_12_gram24_left_eq : splitChild? row27928Orientation.signs box27928_12_gram24_run0 0 0 1 6 (43930297987532) false = box27928_12_gram24_left := by decide +kernel

private def box27928_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram24_run0 0 0 1 6 (43930297987532) true).map Grid.toRows)
private def box27928_12_gram24_right : Option (Grid 12) := box27928_12_gram24_rightRows.map Grid.ofRows
private theorem box27928_12_gram24_right_eq : splitChild? row27928Orientation.signs box27928_12_gram24_run0 0 0 1 6 (43930297987532) true = box27928_12_gram24_right := by decide +kernel

private def box27928_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram24_left.bind (run row27928Orientation.signs 32 0x42b7b274b283b47232918261b4904290219092409420b39842b7b274b983b283b051b490b940b39842b7b0a5b165b983b283b653ba90b4904290ba40b9403210b398a596b98394a0b4902190b9409510b398b065b983b653329140915361926182615061603194a0b94063a9b398ba86b986a386b065b983b6534091536150616031602194a0a391a091409194a02190b398a196b986a06286916391a2916091956192616351b6216021))).map Grid.toRows)
private def box27928_12_gram25_run0 : Option (Grid 12) := box27928_12_gram25_run0Rows.map Grid.ofRows
private theorem box27928_12_gram25_run0_eq : (box27928_12_gram24_left.bind (run row27928Orientation.signs 32 0x42b7b274b283b47232918261b4904290219092409420b39842b7b274b983b283b051b490b940b39842b7b0a5b165b983b283b653ba90b4904290ba40b9403210b398a596b98394a0b4902190b9409510b398b065b983b653329140915361926182615061603194a0b94063a9b398ba86b986a386b065b983b6534091536150616031602194a0a391a091409194a02190b398a196b986a06286916391a2916091956192616351b6216021)) = box27928_12_gram25_run0 := by decide +kernel

private def box27928_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram25_run0.bind (run row27928Orientation.signs 32 0x42b7b274b283b47232918261b4904290219092409420b39842b7b274b983b283b051b490b940b39842b7b0a5b165b983b283b653ba90b4904290ba40b9403210b398a596b98394a0b4902190b9409510b398b065b983b653329140915361926182615061603194a0b940))).map Grid.toRows)
private def box27928_12_gram25_run32 : Option (Grid 12) := box27928_12_gram25_run32Rows.map Grid.ofRows
private theorem box27928_12_gram25_run32_eq : (box27928_12_gram25_run0.bind (run row27928Orientation.signs 32 0x42b7b274b283b47232918261b4904290219092409420b39842b7b274b983b283b051b490b940b39842b7b0a5b165b983b283b653ba90b4904290ba40b9403210b398a596b98394a0b4902190b9409510b398b065b983b653329140915361926182615061603194a0b940)) = box27928_12_gram25_run32 := by decide +kernel

private def box27928_12_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram25_run32.bind (run row27928Orientation.signs 21 0x42b7b274b283b47232918261b4904290219092409420b39842b7b274b983b283b051b490b940b39842b7))).map Grid.toRows)
private def box27928_12_gram25_run64 : Option (Grid 12) := box27928_12_gram25_run64Rows.map Grid.ofRows
private theorem box27928_12_gram25_run64_eq : (box27928_12_gram25_run32.bind (run row27928Orientation.signs 21 0x42b7b274b283b47232918261b4904290219092409420b39842b7b274b983b283b051b490b940b39842b7)) = box27928_12_gram25_run64 := by decide +kernel

private theorem box27928_12_gram25_run : box27928_12_gram24_left.bind (run row27928Orientation.signs 85 0x42b7b274b283b47232918261b4904290219092409420b39842b7b274b983b283b051b490b940b39842b7b0a5b165b983b283b653ba90b4904290ba40b9403210b398a596b98394a0b4902190b9409510b398b065b983b653329140915361926182615061603194a0b94063a9b398ba86b986a386b065b983b6534091536150616031602194a0a391a091409194a02190b398a196b986a06286916391a2916091956192616351b6216021) = box27928_12_gram25_run64 :=
  run_from_eq row27928Orientation.signs 32 53 0x42b7b274b283b47232918261b4904290219092409420b39842b7b274b983b283b051b490b940b39842b7b0a5b165b983b283b653ba90b4904290ba40b9403210b398a596b98394a0b4902190b9409510b398b065b983b653329140915361926182615061603194a0b94063a9b398ba86b986a386b065b983b6534091536150616031602194a0a391a091409194a02190b398a196b986a06286916391a2916091956192616351b6216021 box27928_12_gram25_run0_eq (run_from_eq row27928Orientation.signs 32 21 0x42b7b274b283b47232918261b4904290219092409420b39842b7b274b983b283b051b490b940b39842b7b0a5b165b983b283b653ba90b4904290ba40b9403210b398a596b98394a0b4902190b9409510b398b065b983b653329140915361926182615061603194a0b940 box27928_12_gram25_run32_eq (box27928_12_gram25_run64_eq))

def box27928_12_gram25 : Tree 12 := .close 85 0x42b7b274b283b47232918261b4904290219092409420b39842b7b274b983b283b051b490b940b39842b7b0a5b165b983b283b653ba90b4904290ba40b9403210b398a596b98394a0b4902190b9409510b398b065b983b653329140915361926182615061603194a0b94063a9b398ba86b986a386b065b983b6534091536150616031602194a0a391a091409194a02190b398a196b986a06286916391a2916091956192616351b6216021
private theorem box27928_12_gram25_checked : box27928_12_gram25.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box27928_12_gram25_run (by decide +kernel)

private def box27928_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram24_right.bind (run row27928Orientation.signs 18 0x94a0a2968493a0624391409185619261526194a02190a296a0628691a291609192616031))).map Grid.toRows)
private def box27928_12_gram26_run0 : Option (Grid 12) := box27928_12_gram26_run0Rows.map Grid.ofRows
private theorem box27928_12_gram26_run0_eq : (box27928_12_gram24_right.bind (run row27928Orientation.signs 18 0x94a0a2968493a0624391409185619261526194a02190a296a0628691a291609192616031)) = box27928_12_gram26_run0 := by decide +kernel

private theorem box27928_12_gram26_run : box27928_12_gram24_right.bind (run row27928Orientation.signs 18 0x94a0a2968493a0624391409185619261526194a02190a296a0628691a291609192616031) = box27928_12_gram26_run0 :=
  box27928_12_gram26_run0_eq

private def box27928_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram26_run0 0 0 1 9 (83839239429104) false).map Grid.toRows)
private def box27928_12_gram26_left : Option (Grid 12) := box27928_12_gram26_leftRows.map Grid.ofRows
private theorem box27928_12_gram26_left_eq : splitChild? row27928Orientation.signs box27928_12_gram26_run0 0 0 1 9 (83839239429104) false = box27928_12_gram26_left := by decide +kernel

private def box27928_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram26_run0 0 0 1 9 (83839239429104) true).map Grid.toRows)
private def box27928_12_gram26_right : Option (Grid 12) := box27928_12_gram26_rightRows.map Grid.ofRows
private theorem box27928_12_gram26_right_eq : splitChild? row27928Orientation.signs box27928_12_gram26_run0 0 0 1 9 (83839239429104) true = box27928_12_gram26_right := by decide +kernel

private def box27928_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram26_left.bind (run row27928Orientation.signs 32 0x80728742704242914091948121909240942070b997b884b742b7b983b2838742849142913291409194819261b05194a0b4902190b94097403210b398b198b09884b78764b98370828472764287328491649142913291409192618261974194a0b4902190b9403210b386b0a5b6857364b983b653738271827362764286916491439142913291a091809140918561926182615061ba21532194a021903210b398a596a296a196ba86b986b6858193b083b182a0628691639182913291809160914091956192615261b251903195212190))).map Grid.toRows)
private def box27928_12_gram27_run0 : Option (Grid 12) := box27928_12_gram27_run0Rows.map Grid.ofRows
private theorem box27928_12_gram27_run0_eq : (box27928_12_gram26_left.bind (run row27928Orientation.signs 32 0x80728742704242914091948121909240942070b997b884b742b7b983b2838742849142913291409194819261b05194a0b4902190b94097403210b398b198b09884b78764b98370828472764287328491649142913291409192618261974194a0b4902190b9403210b386b0a5b6857364b983b653738271827362764286916491439142913291a091809140918561926182615061ba21532194a021903210b398a596a296a196ba86b986b6858193b083b182a0628691639182913291809160914091956192615261b251903195212190)) = box27928_12_gram27_run0 := by decide +kernel

private def box27928_12_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram27_run0.bind (run row27928Orientation.signs 32 0x80728742704242914091948121909240942070b997b884b742b7b983b2838742849142913291409194819261b05194a0b4902190b94097403210b398b198b09884b78764b98370828472764287328491649142913291409192618261974194a0b4902190b9403210b386b0a5b6857364b983b653738271827362764286916491439142913291a0918091409185619261))).map Grid.toRows)
private def box27928_12_gram27_run32 : Option (Grid 12) := box27928_12_gram27_run32Rows.map Grid.ofRows
private theorem box27928_12_gram27_run32_eq : (box27928_12_gram27_run0.bind (run row27928Orientation.signs 32 0x80728742704242914091948121909240942070b997b884b742b7b983b2838742849142913291409194819261b05194a0b4902190b94097403210b398b198b09884b78764b98370828472764287328491649142913291409192618261974194a0b4902190b9403210b386b0a5b6857364b983b653738271827362764286916491439142913291a0918091409185619261)) = box27928_12_gram27_run32 := by decide +kernel

private def box27928_12_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram27_run32.bind (run row27928Orientation.signs 32 0x80728742704242914091948121909240942070b997b884b742b7b983b2838742849142913291409194819261b05194a0b4902190b94097403210b398b198b09884b78764b98370828472764287328491))).map Grid.toRows)
private def box27928_12_gram27_run64 : Option (Grid 12) := box27928_12_gram27_run64Rows.map Grid.ofRows
private theorem box27928_12_gram27_run64_eq : (box27928_12_gram27_run32.bind (run row27928Orientation.signs 32 0x80728742704242914091948121909240942070b997b884b742b7b983b2838742849142913291409194819261b05194a0b4902190b94097403210b398b198b09884b78764b98370828472764287328491)) = box27928_12_gram27_run64 := by decide +kernel

private def box27928_12_gram27_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram27_run64.bind (run row27928Orientation.signs 8 0x80728742704242914091948121909240))).map Grid.toRows)
private def box27928_12_gram27_run96 : Option (Grid 12) := box27928_12_gram27_run96Rows.map Grid.ofRows
private theorem box27928_12_gram27_run96_eq : (box27928_12_gram27_run64.bind (run row27928Orientation.signs 8 0x80728742704242914091948121909240)) = box27928_12_gram27_run96 := by decide +kernel

private theorem box27928_12_gram27_run : box27928_12_gram26_left.bind (run row27928Orientation.signs 104 0x80728742704242914091948121909240942070b997b884b742b7b983b2838742849142913291409194819261b05194a0b4902190b94097403210b398b198b09884b78764b98370828472764287328491649142913291409192618261974194a0b4902190b9403210b386b0a5b6857364b983b653738271827362764286916491439142913291a091809140918561926182615061ba21532194a021903210b398a596a296a196ba86b986b6858193b083b182a0628691639182913291809160914091956192615261b251903195212190) = box27928_12_gram27_run96 :=
  run_from_eq row27928Orientation.signs 32 72 0x80728742704242914091948121909240942070b997b884b742b7b983b2838742849142913291409194819261b05194a0b4902190b94097403210b398b198b09884b78764b98370828472764287328491649142913291409192618261974194a0b4902190b9403210b386b0a5b6857364b983b653738271827362764286916491439142913291a091809140918561926182615061ba21532194a021903210b398a596a296a196ba86b986b6858193b083b182a0628691639182913291809160914091956192615261b251903195212190 box27928_12_gram27_run0_eq (run_from_eq row27928Orientation.signs 32 40 0x80728742704242914091948121909240942070b997b884b742b7b983b2838742849142913291409194819261b05194a0b4902190b94097403210b398b198b09884b78764b98370828472764287328491649142913291409192618261974194a0b4902190b9403210b386b0a5b6857364b983b653738271827362764286916491439142913291a0918091409185619261 box27928_12_gram27_run32_eq (run_from_eq row27928Orientation.signs 32 8 0x80728742704242914091948121909240942070b997b884b742b7b983b2838742849142913291409194819261b05194a0b4902190b94097403210b398b198b09884b78764b98370828472764287328491 box27928_12_gram27_run64_eq (box27928_12_gram27_run96_eq)))

def box27928_12_gram27 : Tree 12 := .close 104 0x80728742704242914091948121909240942070b997b884b742b7b983b2838742849142913291409194819261b05194a0b4902190b94097403210b398b198b09884b78764b98370828472764287328491649142913291409192618261974194a0b4902190b9403210b386b0a5b6857364b983b653738271827362764286916491439142913291a091809140918561926182615061ba21532194a021903210b398a596a296a196ba86b986b6858193b083b182a0628691639182913291809160914091956192615261b251903195212190
private theorem box27928_12_gram27_checked : box27928_12_gram27.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box27928_12_gram27_run (by decide +kernel)

private def box27928_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram26_right.bind (run row27928Orientation.signs 32 0x428784918291429194818721219084b771647163873276328491649194a0b49032107364b983b3827382b082a06276426491439182914291329192618261b25194a021903210a29681937362a062764286916491639142913291809160914091926190312190))).map Grid.toRows)
private def box27928_12_gram28_run0 : Option (Grid 12) := box27928_12_gram28_run0Rows.map Grid.ofRows
private theorem box27928_12_gram28_run0_eq : (box27928_12_gram26_right.bind (run row27928Orientation.signs 32 0x428784918291429194818721219084b771647163873276328491649194a0b49032107364b983b3827382b082a06276426491439182914291329192618261b25194a021903210a29681937362a062764286916491639142913291809160914091926190312190)) = box27928_12_gram28_run0 := by decide +kernel

private def box27928_12_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram28_run0.bind (run row27928Orientation.signs 19 0x428784918291429194818721219084b771647163873276328491649194a0b49032107364b983))).map Grid.toRows)
private def box27928_12_gram28_run32 : Option (Grid 12) := box27928_12_gram28_run32Rows.map Grid.ofRows
private theorem box27928_12_gram28_run32_eq : (box27928_12_gram28_run0.bind (run row27928Orientation.signs 19 0x428784918291429194818721219084b771647163873276328491649194a0b49032107364b983)) = box27928_12_gram28_run32 := by decide +kernel

private theorem box27928_12_gram28_run : box27928_12_gram26_right.bind (run row27928Orientation.signs 51 0x428784918291429194818721219084b771647163873276328491649194a0b49032107364b983b3827382b082a06276426491439182914291329192618261b25194a021903210a29681937362a062764286916491639142913291809160914091926190312190) = box27928_12_gram28_run32 :=
  run_from_eq row27928Orientation.signs 32 19 0x428784918291429194818721219084b771647163873276328491649194a0b49032107364b983b3827382b082a06276426491439182914291329192618261b25194a021903210a29681937362a062764286916491639142913291809160914091926190312190 box27928_12_gram28_run0_eq (box27928_12_gram28_run32_eq)

def box27928_12_gram28 : Tree 12 := .close 51 0x428784918291429194818721219084b771647163873276328491649194a0b49032107364b983b3827382b082a06276426491439182914291329192618261b25194a021903210a29681937362a062764286916491639142913291809160914091926190312190
private theorem box27928_12_gram28_checked : box27928_12_gram28.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box27928_12_gram28_run (by decide +kernel)

def box27928_12_gram26 : Tree 12 := .split 18 0x94a0a2968493a0624391409185619261526194a02190a296a0628691a291609192616031 1 9 (83839239429104) box27928_12_gram27 box27928_12_gram28
private theorem box27928_12_gram26_checked : box27928_12_gram26.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box27928_12_gram26_run box27928_12_gram26_left_eq box27928_12_gram26_right_eq box27928_12_gram27_checked box27928_12_gram28_checked

def box27928_12_gram24 : Tree 12 := .split 10 0x94a1a091a0812190a196a0968193b08380919031 1 6 (43930297987532) box27928_12_gram25 box27928_12_gram26
private theorem box27928_12_gram24_checked : box27928_12_gram24.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box27928_12_gram24_run box27928_12_gram24_left_eq box27928_12_gram24_right_eq box27928_12_gram25_checked box27928_12_gram26_checked

private def box27928_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram23_right.bind (run row27928Orientation.signs 8 0xa091a0812190a196a096819380919031))).map Grid.toRows)
private def box27928_12_gram29_run0 : Option (Grid 12) := box27928_12_gram29_run0Rows.map Grid.ofRows
private theorem box27928_12_gram29_run0_eq : (box27928_12_gram23_right.bind (run row27928Orientation.signs 8 0xa091a0812190a196a096819380919031)) = box27928_12_gram29_run0 := by decide +kernel

private theorem box27928_12_gram29_run : box27928_12_gram23_right.bind (run row27928Orientation.signs 8 0xa091a0812190a196a096819380919031) = box27928_12_gram29_run0 :=
  box27928_12_gram29_run0_eq

private def box27928_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram29_run0 0 0 1 6 (43930297987532) false).map Grid.toRows)
private def box27928_12_gram29_left : Option (Grid 12) := box27928_12_gram29_leftRows.map Grid.ofRows
private theorem box27928_12_gram29_left_eq : splitChild? row27928Orientation.signs box27928_12_gram29_run0 0 0 1 6 (43930297987532) false = box27928_12_gram29_left := by decide +kernel

private def box27928_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram29_run0 0 0 1 6 (43930297987532) true).map Grid.toRows)
private def box27928_12_gram29_right : Option (Grid 12) := box27928_12_gram29_rightRows.map Grid.ofRows
private theorem box27928_12_gram29_right_eq : splitChild? row27928Orientation.signs box27928_12_gram29_run0 0 0 1 6 (43930297987532) true = box27928_12_gram29_right := by decide +kernel

private def box27928_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram29_left.bind (run row27928Orientation.signs 12 0x84934391409194a0a296a062a29160915461926150616021))).map Grid.toRows)
private def box27928_12_gram30_run0 : Option (Grid 12) := box27928_12_gram30_run0Rows.map Grid.ofRows
private theorem box27928_12_gram30_run0_eq : (box27928_12_gram29_left.bind (run row27928Orientation.signs 12 0x84934391409194a0a296a062a29160915461926150616021)) = box27928_12_gram30_run0 := by decide +kernel

private theorem box27928_12_gram30_run : box27928_12_gram29_left.bind (run row27928Orientation.signs 12 0x84934391409194a0a296a062a29160915461926150616021) = box27928_12_gram30_run0 :=
  box27928_12_gram30_run0_eq

private def box27928_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram30_run0 0 0 1 9 (105113888198439) false).map Grid.toRows)
private def box27928_12_gram30_left : Option (Grid 12) := box27928_12_gram30_leftRows.map Grid.ofRows
private theorem box27928_12_gram30_left_eq : splitChild? row27928Orientation.signs box27928_12_gram30_run0 0 0 1 9 (105113888198439) false = box27928_12_gram30_left := by decide +kernel

private def box27928_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram30_run0 0 0 1 9 (105113888198439) true).map Grid.toRows)
private def box27928_12_gram30_right : Option (Grid 12) := box27928_12_gram30_rightRows.map Grid.ofRows
private theorem box27928_12_gram30_right_eq : splitChild? row27928Orientation.signs box27928_12_gram30_run0 0 0 1 9 (105113888198439) true = box27928_12_gram30_right := by decide +kernel

private def box27928_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram30_left.bind (run row27928Orientation.signs 32 0x8421429021909240942084b74287873284914291329192618261b45194a021903210b186a095b685736473827362a0627642869164914391429132918561926182615061954185315431602194a021903210a2968193a0628691639143916091409192619031602194a02190))).map Grid.toRows)
private def box27928_12_gram31_run0 : Option (Grid 12) := box27928_12_gram31_run0Rows.map Grid.ofRows
private theorem box27928_12_gram31_run0_eq : (box27928_12_gram30_left.bind (run row27928Orientation.signs 32 0x8421429021909240942084b74287873284914291329192618261b45194a021903210b186a095b685736473827362a0627642869164914391429132918561926182615061954185315431602194a021903210a2968193a0628691639143916091409192619031602194a02190)) = box27928_12_gram31_run0 := by decide +kernel

private def box27928_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram31_run0.bind (run row27928Orientation.signs 22 0x8421429021909240942084b74287873284914291329192618261b45194a021903210b186a095b68573647382))).map Grid.toRows)
private def box27928_12_gram31_run32 : Option (Grid 12) := box27928_12_gram31_run32Rows.map Grid.ofRows
private theorem box27928_12_gram31_run32_eq : (box27928_12_gram31_run0.bind (run row27928Orientation.signs 22 0x8421429021909240942084b74287873284914291329192618261b45194a021903210b186a095b68573647382)) = box27928_12_gram31_run32 := by decide +kernel

private theorem box27928_12_gram31_run : box27928_12_gram30_left.bind (run row27928Orientation.signs 54 0x8421429021909240942084b74287873284914291329192618261b45194a021903210b186a095b685736473827362a0627642869164914391429132918561926182615061954185315431602194a021903210a2968193a0628691639143916091409192619031602194a02190) = box27928_12_gram31_run32 :=
  run_from_eq row27928Orientation.signs 32 22 0x8421429021909240942084b74287873284914291329192618261b45194a021903210b186a095b685736473827362a0627642869164914391429132918561926182615061954185315431602194a021903210a2968193a0628691639143916091409192619031602194a02190 box27928_12_gram31_run0_eq (box27928_12_gram31_run32_eq)

def box27928_12_gram31 : Tree 12 := .close 54 0x8421429021909240942084b74287873284914291329192618261b45194a021903210b186a095b685736473827362a0627642869164914391429132918561926182615061954185315431602194a021903210a2968193a0628691639143916091409192619031602194a02190
private theorem box27928_12_gram31_checked : box27928_12_gram31.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box27928_12_gram31_run (by decide +kernel)

private def box27928_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram30_right.bind (run row27928Orientation.signs 32 0x9042409194819281428184618241642121309420321084b742878472873284918291429132918261b4514051543194a021303210b186a095b685736473827362a06276428691649143918291429132918561926182615061405195415431602194a04290219085103210a2968193a06286916391439180916091409192619031602194a02190))).map Grid.toRows)
private def box27928_12_gram32_run0 : Option (Grid 12) := box27928_12_gram32_run0Rows.map Grid.ofRows
private theorem box27928_12_gram32_run0_eq : (box27928_12_gram30_right.bind (run row27928Orientation.signs 32 0x9042409194819281428184618241642121309420321084b742878472873284918291429132918261b4514051543194a021303210b186a095b685736473827362a06276428691649143918291429132918561926182615061405195415431602194a04290219085103210a2968193a06286916391439180916091409192619031602194a02190)) = box27928_12_gram32_run0 := by decide +kernel

private def box27928_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram32_run0.bind (run row27928Orientation.signs 32 0x9042409194819281428184618241642121309420321084b742878472873284918291429132918261b4514051543194a021303210b186a095b685736473827362a06276428691))).map Grid.toRows)
private def box27928_12_gram32_run32 : Option (Grid 12) := box27928_12_gram32_run32Rows.map Grid.ofRows
private theorem box27928_12_gram32_run32_eq : (box27928_12_gram32_run0.bind (run row27928Orientation.signs 32 0x9042409194819281428184618241642121309420321084b742878472873284918291429132918261b4514051543194a021303210b186a095b685736473827362a06276428691)) = box27928_12_gram32_run32 := by decide +kernel

private def box27928_12_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram32_run32.bind (run row27928Orientation.signs 3 0x904240919481))).map Grid.toRows)
private def box27928_12_gram32_run64 : Option (Grid 12) := box27928_12_gram32_run64Rows.map Grid.ofRows
private theorem box27928_12_gram32_run64_eq : (box27928_12_gram32_run32.bind (run row27928Orientation.signs 3 0x904240919481)) = box27928_12_gram32_run64 := by decide +kernel

private theorem box27928_12_gram32_run : box27928_12_gram30_right.bind (run row27928Orientation.signs 67 0x9042409194819281428184618241642121309420321084b742878472873284918291429132918261b4514051543194a021303210b186a095b685736473827362a06276428691649143918291429132918561926182615061405195415431602194a04290219085103210a2968193a06286916391439180916091409192619031602194a02190) = box27928_12_gram32_run64 :=
  run_from_eq row27928Orientation.signs 32 35 0x9042409194819281428184618241642121309420321084b742878472873284918291429132918261b4514051543194a021303210b186a095b685736473827362a06276428691649143918291429132918561926182615061405195415431602194a04290219085103210a2968193a06286916391439180916091409192619031602194a02190 box27928_12_gram32_run0_eq (run_from_eq row27928Orientation.signs 32 3 0x9042409194819281428184618241642121309420321084b742878472873284918291429132918261b4514051543194a021303210b186a095b685736473827362a06276428691 box27928_12_gram32_run32_eq (box27928_12_gram32_run64_eq))

def box27928_12_gram32 : Tree 12 := .close 67 0x9042409194819281428184618241642121309420321084b742878472873284918291429132918261b4514051543194a021303210b186a095b685736473827362a06276428691649143918291429132918561926182615061405195415431602194a04290219085103210a2968193a06286916391439180916091409192619031602194a02190
private theorem box27928_12_gram32_checked : box27928_12_gram32.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box27928_12_gram32_run (by decide +kernel)

def box27928_12_gram30 : Tree 12 := .split 12 0x84934391409194a0a296a062a29160915461926150616021 1 9 (105113888198439) box27928_12_gram31 box27928_12_gram32
private theorem box27928_12_gram30_checked : box27928_12_gram30.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram29_left = true :=
  Tree.checkToFrom_split_eq box27928_12_gram30_run box27928_12_gram30_left_eq box27928_12_gram30_right_eq box27928_12_gram31_checked box27928_12_gram32_checked

private def box27928_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram29_right.bind (run row27928Orientation.signs 29 0x94a073a4a762a0623210a2966092926121904091926194a021908493a062a3914391926194a02190a296a196a0628691a2919461436192616031))).map Grid.toRows)
private def box27928_12_gram33_run0 : Option (Grid 12) := box27928_12_gram33_run0Rows.map Grid.ofRows
private theorem box27928_12_gram33_run0_eq : (box27928_12_gram29_right.bind (run row27928Orientation.signs 29 0x94a073a4a762a0623210a2966092926121904091926194a021908493a062a3914391926194a02190a296a196a0628691a2919461436192616031)) = box27928_12_gram33_run0 := by decide +kernel

private theorem box27928_12_gram33_run : box27928_12_gram29_right.bind (run row27928Orientation.signs 29 0x94a073a4a762a0623210a2966092926121904091926194a021908493a062a3914391926194a02190a296a196a0628691a2919461436192616031) = box27928_12_gram33_run0 :=
  box27928_12_gram33_run0_eq

private def box27928_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram33_run0 0 0 1 9 (105113888198439) false).map Grid.toRows)
private def box27928_12_gram33_left : Option (Grid 12) := box27928_12_gram33_leftRows.map Grid.ofRows
private theorem box27928_12_gram33_left_eq : splitChild? row27928Orientation.signs box27928_12_gram33_run0 0 0 1 9 (105113888198439) false = box27928_12_gram33_left := by decide +kernel

private def box27928_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram33_run0 0 0 1 9 (105113888198439) true).map Grid.toRows)
private def box27928_12_gram33_right : Option (Grid 12) := box27928_12_gram33_rightRows.map Grid.ofRows
private theorem box27928_12_gram33_right_eq : splitChild? row27928Orientation.signs box27928_12_gram33_run0 0 0 1 9 (105113888198439) true = box27928_12_gram33_right := by decide +kernel

private def box27928_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram33_left.bind (run row27928Orientation.signs 32 0x642121909240942042878732849182914291329140919261826194a021903210736481937382a06276428691649163914391829142913291a091609140919261826190312190))).map Grid.toRows)
private def box27928_12_gram34_run0 : Option (Grid 12) := box27928_12_gram34_run0Rows.map Grid.ofRows
private theorem box27928_12_gram34_run0_eq : (box27928_12_gram33_left.bind (run row27928Orientation.signs 32 0x642121909240942042878732849182914291329140919261826194a021903210736481937382a06276428691649163914391829142913291a091609140919261826190312190)) = box27928_12_gram34_run0 := by decide +kernel

private def box27928_12_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram34_run0.bind (run row27928Orientation.signs 3 0x642121909240))).map Grid.toRows)
private def box27928_12_gram34_run32 : Option (Grid 12) := box27928_12_gram34_run32Rows.map Grid.ofRows
private theorem box27928_12_gram34_run32_eq : (box27928_12_gram34_run0.bind (run row27928Orientation.signs 3 0x642121909240)) = box27928_12_gram34_run32 := by decide +kernel

private theorem box27928_12_gram34_run : box27928_12_gram33_left.bind (run row27928Orientation.signs 35 0x642121909240942042878732849182914291329140919261826194a021903210736481937382a06276428691649163914391829142913291a091609140919261826190312190) = box27928_12_gram34_run32 :=
  run_from_eq row27928Orientation.signs 32 3 0x642121909240942042878732849182914291329140919261826194a021903210736481937382a06276428691649163914391829142913291a091609140919261826190312190 box27928_12_gram34_run0_eq (box27928_12_gram34_run32_eq)

def box27928_12_gram34 : Tree 12 := .close 35 0x642121909240942042878732849182914291329140919261826194a021903210736481937382a06276428691649163914391829142913291a091609140919261826190312190
private theorem box27928_12_gram34_checked : box27928_12_gram34.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box27928_12_gram34_run (by decide +kernel)

private def box27928_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram33_right.bind (run row27928Orientation.signs 29 0x64212190924094204287874287328491829142918461826194a0219073648193a062764286916491439142913291609140919461926190312190))).map Grid.toRows)
private def box27928_12_gram35_run0 : Option (Grid 12) := box27928_12_gram35_run0Rows.map Grid.ofRows
private theorem box27928_12_gram35_run0_eq : (box27928_12_gram33_right.bind (run row27928Orientation.signs 29 0x64212190924094204287874287328491829142918461826194a0219073648193a062764286916491439142913291609140919461926190312190)) = box27928_12_gram35_run0 := by decide +kernel

private theorem box27928_12_gram35_run : box27928_12_gram33_right.bind (run row27928Orientation.signs 29 0x64212190924094204287874287328491829142918461826194a0219073648193a062764286916491439142913291609140919461926190312190) = box27928_12_gram35_run0 :=
  box27928_12_gram35_run0_eq

def box27928_12_gram35 : Tree 12 := .close 29 0x64212190924094204287874287328491829142918461826194a0219073648193a062764286916491439142913291609140919461926190312190
private theorem box27928_12_gram35_checked : box27928_12_gram35.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box27928_12_gram35_run (by decide +kernel)

def box27928_12_gram33 : Tree 12 := .split 29 0x94a073a4a762a0623210a2966092926121904091926194a021908493a062a3914391926194a02190a296a196a0628691a2919461436192616031 1 9 (105113888198439) box27928_12_gram34 box27928_12_gram35
private theorem box27928_12_gram33_checked : box27928_12_gram33.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram29_right = true :=
  Tree.checkToFrom_split_eq box27928_12_gram33_run box27928_12_gram33_left_eq box27928_12_gram33_right_eq box27928_12_gram34_checked box27928_12_gram35_checked

def box27928_12_gram29 : Tree 12 := .split 8 0xa091a0812190a196a096819380919031 1 6 (43930297987532) box27928_12_gram30 box27928_12_gram33
private theorem box27928_12_gram29_checked : box27928_12_gram29.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box27928_12_gram29_run box27928_12_gram29_left_eq box27928_12_gram29_right_eq box27928_12_gram30_checked box27928_12_gram33_checked

def box27928_12_gram23 : Tree 12 := .split 1 0x6031 1 9 (94476563813772) box27928_12_gram24 box27928_12_gram29
private theorem box27928_12_gram23_checked : box27928_12_gram23.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box27928_12_gram23_run box27928_12_gram23_left_eq box27928_12_gram23_right_eq box27928_12_gram24_checked box27928_12_gram29_checked

private def box27928_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram22_right.bind (run row27928Orientation.signs 2 0xa1966031))).map Grid.toRows)
private def box27928_12_gram36_run0 : Option (Grid 12) := box27928_12_gram36_run0Rows.map Grid.ofRows
private theorem box27928_12_gram36_run0_eq : (box27928_12_gram22_right.bind (run row27928Orientation.signs 2 0xa1966031)) = box27928_12_gram36_run0 := by decide +kernel

private theorem box27928_12_gram36_run : box27928_12_gram22_right.bind (run row27928Orientation.signs 2 0xa1966031) = box27928_12_gram36_run0 :=
  box27928_12_gram36_run0_eq

private def box27928_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram36_run0 0 0 1 9 (94476563813772) false).map Grid.toRows)
private def box27928_12_gram36_left : Option (Grid 12) := box27928_12_gram36_leftRows.map Grid.ofRows
private theorem box27928_12_gram36_left_eq : splitChild? row27928Orientation.signs box27928_12_gram36_run0 0 0 1 9 (94476563813772) false = box27928_12_gram36_left := by decide +kernel

private def box27928_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram36_run0 0 0 1 9 (94476563813772) true).map Grid.toRows)
private def box27928_12_gram36_right : Option (Grid 12) := box27928_12_gram36_rightRows.map Grid.ofRows
private theorem box27928_12_gram36_right_eq : splitChild? row27928Orientation.signs box27928_12_gram36_run0 0 0 1 9 (94476563813772) true = box27928_12_gram36_right := by decide +kernel

private def box27928_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram36_left.bind (run row27928Orientation.signs 16 0x8493439194a0a062a091a081a02160212190a296a196a2918091926190312190))).map Grid.toRows)
private def box27928_12_gram37_run0 : Option (Grid 12) := box27928_12_gram37_run0Rows.map Grid.ofRows
private theorem box27928_12_gram37_run0_eq : (box27928_12_gram36_left.bind (run row27928Orientation.signs 16 0x8493439194a0a062a091a081a02160212190a296a196a2918091926190312190)) = box27928_12_gram37_run0 := by decide +kernel

private theorem box27928_12_gram37_run : box27928_12_gram36_left.bind (run row27928Orientation.signs 16 0x8493439194a0a062a091a081a02160212190a296a196a2918091926190312190) = box27928_12_gram37_run0 :=
  box27928_12_gram37_run0_eq

private def box27928_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram37_run0 0 0 1 6 (78614570993680) false).map Grid.toRows)
private def box27928_12_gram37_left : Option (Grid 12) := box27928_12_gram37_leftRows.map Grid.ofRows
private theorem box27928_12_gram37_left_eq : splitChild? row27928Orientation.signs box27928_12_gram37_run0 0 0 1 6 (78614570993680) false = box27928_12_gram37_left := by decide +kernel

private def box27928_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram37_run0 0 0 1 6 (78614570993680) true).map Grid.toRows)
private def box27928_12_gram37_right : Option (Grid 12) := box27928_12_gram37_rightRows.map Grid.ofRows
private theorem box27928_12_gram37_right_eq : splitChild? row27928Orientation.signs box27928_12_gram37_run0 0 0 1 6 (78614570993680) true = box27928_12_gram37_right := by decide +kernel

private def box27928_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram37_left.bind (run row27928Orientation.signs 18 0x94a0a29673a4a762a062a39143914091926194a02190a296a196a0626091409192616031))).map Grid.toRows)
private def box27928_12_gram38_run0 : Option (Grid 12) := box27928_12_gram38_run0Rows.map Grid.ofRows
private theorem box27928_12_gram38_run0_eq : (box27928_12_gram37_left.bind (run row27928Orientation.signs 18 0x94a0a29673a4a762a062a39143914091926194a02190a296a196a0626091409192616031)) = box27928_12_gram38_run0 := by decide +kernel

private theorem box27928_12_gram38_run : box27928_12_gram37_left.bind (run row27928Orientation.signs 18 0x94a0a29673a4a762a062a39143914091926194a02190a296a196a0626091409192616031) = box27928_12_gram38_run0 :=
  box27928_12_gram38_run0_eq

private def box27928_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram38_run0 0 0 1 9 (83839239429104) false).map Grid.toRows)
private def box27928_12_gram38_left : Option (Grid 12) := box27928_12_gram38_leftRows.map Grid.ofRows
private theorem box27928_12_gram38_left_eq : splitChild? row27928Orientation.signs box27928_12_gram38_run0 0 0 1 9 (83839239429104) false = box27928_12_gram38_left := by decide +kernel

private def box27928_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram38_run0 0 0 1 9 (83839239429104) true).map Grid.toRows)
private def box27928_12_gram38_right : Option (Grid 12) := box27928_12_gram38_rightRows.map Grid.ofRows
private theorem box27928_12_gram38_right_eq : splitChild? row27928Orientation.signs box27928_12_gram38_run0 0 0 1 9 (83839239429104) true = box27928_12_gram38_right := by decide +kernel

private def box27928_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram38_left.bind (run row27928Orientation.signs 29 0x642042878742873284918291429140919261326194a02190736481937382a0627642649163914391829142913291a09160914091926190312190))).map Grid.toRows)
private def box27928_12_gram39_run0 : Option (Grid 12) := box27928_12_gram39_run0Rows.map Grid.ofRows
private theorem box27928_12_gram39_run0_eq : (box27928_12_gram38_left.bind (run row27928Orientation.signs 29 0x642042878742873284918291429140919261326194a02190736481937382a0627642649163914391829142913291a09160914091926190312190)) = box27928_12_gram39_run0 := by decide +kernel

private theorem box27928_12_gram39_run : box27928_12_gram38_left.bind (run row27928Orientation.signs 29 0x642042878742873284918291429140919261326194a02190736481937382a0627642649163914391829142913291a09160914091926190312190) = box27928_12_gram39_run0 :=
  box27928_12_gram39_run0_eq

def box27928_12_gram39 : Tree 12 := .close 29 0x642042878742873284918291429140919261326194a02190736481937382a0627642649163914391829142913291a09160914091926190312190
private theorem box27928_12_gram39_checked : box27928_12_gram39.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram38_left = true :=
  Tree.checkToFrom_close_eq box27928_12_gram39_run (by decide +kernel)

private def box27928_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram38_right.bind (run row27928Orientation.signs 22 0x42878742873284918291429194a0219073648193a06276426491439142913291609140919461926132619031))).map Grid.toRows)
private def box27928_12_gram40_run0 : Option (Grid 12) := box27928_12_gram40_run0Rows.map Grid.ofRows
private theorem box27928_12_gram40_run0_eq : (box27928_12_gram38_right.bind (run row27928Orientation.signs 22 0x42878742873284918291429194a0219073648193a06276426491439142913291609140919461926132619031)) = box27928_12_gram40_run0 := by decide +kernel

private theorem box27928_12_gram40_run : box27928_12_gram38_right.bind (run row27928Orientation.signs 22 0x42878742873284918291429194a0219073648193a06276426491439142913291609140919461926132619031) = box27928_12_gram40_run0 :=
  box27928_12_gram40_run0_eq

def box27928_12_gram40 : Tree 12 := .close 22 0x42878742873284918291429194a0219073648193a06276426491439142913291609140919461926132619031
private theorem box27928_12_gram40_checked : box27928_12_gram40.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram38_right = true :=
  Tree.checkToFrom_close_eq box27928_12_gram40_run (by decide +kernel)

def box27928_12_gram38 : Tree 12 := .split 18 0x94a0a29673a4a762a062a39143914091926194a02190a296a196a0626091409192616031 1 9 (83839239429104) box27928_12_gram39 box27928_12_gram40
private theorem box27928_12_gram38_checked : box27928_12_gram38.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram37_left = true :=
  Tree.checkToFrom_split_eq box27928_12_gram38_run box27928_12_gram38_left_eq box27928_12_gram38_right_eq box27928_12_gram39_checked box27928_12_gram40_checked

private def box27928_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram37_right.bind (run row27928Orientation.signs 2 0x92102196))).map Grid.toRows)
private def box27928_12_gram41_run0 : Option (Grid 12) := box27928_12_gram41_run0Rows.map Grid.ofRows
private theorem box27928_12_gram41_run0_eq : (box27928_12_gram37_right.bind (run row27928Orientation.signs 2 0x92102196)) = box27928_12_gram41_run0 := by decide +kernel

private theorem box27928_12_gram41_run : box27928_12_gram37_right.bind (run row27928Orientation.signs 2 0x92102196) = box27928_12_gram41_run0 :=
  box27928_12_gram41_run0_eq

def box27928_12_gram41 : Tree 12 := .close 2 0x92102196
private theorem box27928_12_gram41_checked : box27928_12_gram41.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box27928_12_gram41_run (by decide +kernel)

def box27928_12_gram37 : Tree 12 := .split 16 0x8493439194a0a062a091a081a02160212190a296a196a2918091926190312190 1 6 (78614570993680) box27928_12_gram38 box27928_12_gram41
private theorem box27928_12_gram37_checked : box27928_12_gram37.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box27928_12_gram37_run box27928_12_gram37_left_eq box27928_12_gram37_right_eq box27928_12_gram38_checked box27928_12_gram41_checked

private def box27928_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram36_right.bind (run row27928Orientation.signs 4 0x9210219690312190))).map Grid.toRows)
private def box27928_12_gram42_run0 : Option (Grid 12) := box27928_12_gram42_run0Rows.map Grid.ofRows
private theorem box27928_12_gram42_run0_eq : (box27928_12_gram36_right.bind (run row27928Orientation.signs 4 0x9210219690312190)) = box27928_12_gram42_run0 := by decide +kernel

private theorem box27928_12_gram42_run : box27928_12_gram36_right.bind (run row27928Orientation.signs 4 0x9210219690312190) = box27928_12_gram42_run0 :=
  box27928_12_gram42_run0_eq

def box27928_12_gram42 : Tree 12 := .close 4 0x9210219690312190
private theorem box27928_12_gram42_checked : box27928_12_gram42.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box27928_12_gram42_run (by decide +kernel)

def box27928_12_gram36 : Tree 12 := .split 2 0xa1966031 1 9 (94476563813772) box27928_12_gram37 box27928_12_gram42
private theorem box27928_12_gram36_checked : box27928_12_gram36.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram22_right = true :=
  Tree.checkToFrom_split_eq box27928_12_gram36_run box27928_12_gram36_left_eq box27928_12_gram36_right_eq box27928_12_gram37_checked box27928_12_gram42_checked

def box27928_12_gram22 : Tree 12 := .split 2 0x81939031 1 6 (61272434490606) box27928_12_gram23 box27928_12_gram36
theorem box27928_12_gram22_checked : box27928_12_gram22.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27928_12_gram22_run box27928_12_gram22_left_eq box27928_12_gram22_right_eq box27928_12_gram23_checked box27928_12_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
