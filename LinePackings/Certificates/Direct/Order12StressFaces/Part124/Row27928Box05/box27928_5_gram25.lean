module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box05.Bounds

/-! # Gram checks for row 27928 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27928_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram1_right.bind (run row27928Orientation.signs 3 0x91622190b165))).map Grid.toRows)
private def box27928_5_gram25_run0 : Option (Grid 12) := box27928_5_gram25_run0Rows.map Grid.ofRows
private theorem box27928_5_gram25_run0_eq : (box27928_5_gram1_right.bind (run row27928Orientation.signs 3 0x91622190b165)) = box27928_5_gram25_run0 := by decide +kernel

private theorem box27928_5_gram25_run : box27928_5_gram1_right.bind (run row27928Orientation.signs 3 0x91622190b165) = box27928_5_gram25_run0 :=
  box27928_5_gram25_run0_eq

private def box27928_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_5_gram25_run0 0 0 1 9 (60928747110779) false).map Grid.toRows)
private def box27928_5_gram25_left : Option (Grid 12) := box27928_5_gram25_leftRows.map Grid.ofRows
private theorem box27928_5_gram25_left_eq : splitChild? row27928Orientation.signs box27928_5_gram25_run0 0 0 1 9 (60928747110779) false = box27928_5_gram25_left := by decide +kernel

private def box27928_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_5_gram25_run0 0 0 1 9 (60928747110779) true).map Grid.toRows)
private def box27928_5_gram25_right : Option (Grid 12) := box27928_5_gram25_rightRows.map Grid.ofRows
private theorem box27928_5_gram25_right_eq : splitChild? row27928Orientation.signs box27928_5_gram25_run0 0 0 1 9 (60928747110779) true = box27928_5_gram25_right := by decide +kernel

private def box27928_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram25_left.bind (run row27928Orientation.signs 3 0x619282912190))).map Grid.toRows)
private def box27928_5_gram26_run0 : Option (Grid 12) := box27928_5_gram26_run0Rows.map Grid.ofRows
private theorem box27928_5_gram26_run0_eq : (box27928_5_gram25_left.bind (run row27928Orientation.signs 3 0x619282912190)) = box27928_5_gram26_run0 := by decide +kernel

private theorem box27928_5_gram26_run : box27928_5_gram25_left.bind (run row27928Orientation.signs 3 0x619282912190) = box27928_5_gram26_run0 :=
  box27928_5_gram26_run0_eq

private def box27928_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_5_gram26_run0 0 0 1 6 (119916930332890) false).map Grid.toRows)
private def box27928_5_gram26_left : Option (Grid 12) := box27928_5_gram26_leftRows.map Grid.ofRows
private theorem box27928_5_gram26_left_eq : splitChild? row27928Orientation.signs box27928_5_gram26_run0 0 0 1 6 (119916930332890) false = box27928_5_gram26_left := by decide +kernel

private def box27928_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_5_gram26_run0 0 0 1 6 (119916930332890) true).map Grid.toRows)
private def box27928_5_gram26_right : Option (Grid 12) := box27928_5_gram26_rightRows.map Grid.ofRows
private theorem box27928_5_gram26_right_eq : splitChild? row27928Orientation.signs box27928_5_gram26_run0 0 0 1 6 (119916930332890) true = box27928_5_gram26_right := by decide +kernel

private def box27928_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram26_left.bind (run row27928Orientation.signs 2 0xa1968621))).map Grid.toRows)
private def box27928_5_gram27_run0 : Option (Grid 12) := box27928_5_gram27_run0Rows.map Grid.ofRows
private theorem box27928_5_gram27_run0_eq : (box27928_5_gram26_left.bind (run row27928Orientation.signs 2 0xa1968621)) = box27928_5_gram27_run0 := by decide +kernel

private theorem box27928_5_gram27_run : box27928_5_gram26_left.bind (run row27928Orientation.signs 2 0xa1968621) = box27928_5_gram27_run0 :=
  box27928_5_gram27_run0_eq

private def box27928_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_5_gram27_run0 0 0 1 9 (42218413252049) false).map Grid.toRows)
private def box27928_5_gram27_left : Option (Grid 12) := box27928_5_gram27_leftRows.map Grid.ofRows
private theorem box27928_5_gram27_left_eq : splitChild? row27928Orientation.signs box27928_5_gram27_run0 0 0 1 9 (42218413252049) false = box27928_5_gram27_left := by decide +kernel

private def box27928_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_5_gram27_run0 0 0 1 9 (42218413252049) true).map Grid.toRows)
private def box27928_5_gram27_right : Option (Grid 12) := box27928_5_gram27_rightRows.map Grid.ofRows
private theorem box27928_5_gram27_right_eq : splitChild? row27928Orientation.signs box27928_5_gram27_run0 0 0 1 9 (42218413252049) true = box27928_5_gram27_right := by decide +kernel

private def box27928_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram27_left.bind (run row27928Orientation.signs 26 0x846364919521219084a994a09083a0628091a29690836083a09180918193a06286914391a2916091926152619431903160212190))).map Grid.toRows)
private def box27928_5_gram28_run0 : Option (Grid 12) := box27928_5_gram28_run0Rows.map Grid.ofRows
private theorem box27928_5_gram28_run0_eq : (box27928_5_gram27_left.bind (run row27928Orientation.signs 26 0x846364919521219084a994a09083a0628091a29690836083a09180918193a06286914391a2916091926152619431903160212190)) = box27928_5_gram28_run0 := by decide +kernel

private theorem box27928_5_gram28_run : box27928_5_gram27_left.bind (run row27928Orientation.signs 26 0x846364919521219084a994a09083a0628091a29690836083a09180918193a06286914391a2916091926152619431903160212190) = box27928_5_gram28_run0 :=
  box27928_5_gram28_run0_eq

private def box27928_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_5_gram28_run0 0 0 1 6 (104598348019436) false).map Grid.toRows)
private def box27928_5_gram28_left : Option (Grid 12) := box27928_5_gram28_leftRows.map Grid.ofRows
private theorem box27928_5_gram28_left_eq : splitChild? row27928Orientation.signs box27928_5_gram28_run0 0 0 1 6 (104598348019436) false = box27928_5_gram28_left := by decide +kernel

private def box27928_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_5_gram28_run0 0 0 1 6 (104598348019436) true).map Grid.toRows)
private def box27928_5_gram28_right : Option (Grid 12) := box27928_5_gram28_rightRows.map Grid.ofRows
private theorem box27928_5_gram28_right_eq : splitChild? row27928Orientation.signs box27928_5_gram28_run0 0 0 1 6 (104598348019436) true = box27928_5_gram28_right := by decide +kernel

private def box27928_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram28_left.bind (run row27928Orientation.signs 32 0x942121309420321032b842b72194b274b253b472b491b39842b7b186b274b983b653b253b491b39842b7b186b983b653b253b491b490b398b186b983b65342914091b061b398b186b695b98394a1b398a196b0839083b9538691829180916091956153619261526132616031))).map Grid.toRows)
private def box27928_5_gram29_run0 : Option (Grid 12) := box27928_5_gram29_run0Rows.map Grid.ofRows
private theorem box27928_5_gram29_run0_eq : (box27928_5_gram28_left.bind (run row27928Orientation.signs 32 0x942121309420321032b842b72194b274b253b472b491b39842b7b186b274b983b653b253b491b39842b7b186b983b653b253b491b490b398b186b983b65342914091b061b398b186b695b98394a1b398a196b0839083b9538691829180916091956153619261526132616031)) = box27928_5_gram29_run0 := by decide +kernel

private def box27928_5_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram29_run0.bind (run row27928Orientation.signs 22 0x942121309420321032b842b72194b274b253b472b491b39842b7b186b274b983b653b253b491b39842b7b186))).map Grid.toRows)
private def box27928_5_gram29_run32 : Option (Grid 12) := box27928_5_gram29_run32Rows.map Grid.ofRows
private theorem box27928_5_gram29_run32_eq : (box27928_5_gram29_run0.bind (run row27928Orientation.signs 22 0x942121309420321032b842b72194b274b253b472b491b39842b7b186b274b983b653b253b491b39842b7b186)) = box27928_5_gram29_run32 := by decide +kernel

private theorem box27928_5_gram29_run : box27928_5_gram28_left.bind (run row27928Orientation.signs 54 0x942121309420321032b842b72194b274b253b472b491b39842b7b186b274b983b653b253b491b39842b7b186b983b653b253b491b490b398b186b983b65342914091b061b398b186b695b98394a1b398a196b0839083b9538691829180916091956153619261526132616031) = box27928_5_gram29_run32 :=
  run_from_eq row27928Orientation.signs 32 22 0x942121309420321032b842b72194b274b253b472b491b39842b7b186b274b983b653b253b491b39842b7b186b983b653b253b491b490b398b186b983b65342914091b061b398b186b695b98394a1b398a196b0839083b9538691829180916091956153619261526132616031 box27928_5_gram29_run0_eq (box27928_5_gram29_run32_eq)

def box27928_5_gram29 : Tree 12 := .close 54 0x942121309420321032b842b72194b274b253b472b491b39842b7b186b274b983b653b253b491b39842b7b186b983b653b253b491b490b398b186b983b65342914091b061b398b186b695b98394a1b398a196b0839083b9538691829180916091956153619261526132616031
private theorem box27928_5_gram29_checked : box27928_5_gram29.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram28_left = true :=
  Tree.checkToFrom_close_eq box27928_5_gram29_run (by decide +kernel)

private def box27928_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram28_right.bind (run row27928Orientation.signs 32 0xb294b274b983b472b4914291942042b7b386b186b274b983b653b253b472b49194a042b7b486b386b186b983b283b653849164914291409194a0b386b6534091532194a0b398b983a06252613210b398a2962196b165b953869182916091956192616031))).map Grid.toRows)
private def box27928_5_gram30_run0 : Option (Grid 12) := box27928_5_gram30_run0Rows.map Grid.ofRows
private theorem box27928_5_gram30_run0_eq : (box27928_5_gram28_right.bind (run row27928Orientation.signs 32 0xb294b274b983b472b4914291942042b7b386b186b274b983b653b253b472b49194a042b7b486b386b186b983b283b653849164914291409194a0b386b6534091532194a0b398b983a06252613210b398a2962196b165b953869182916091956192616031)) = box27928_5_gram30_run0 := by decide +kernel

private def box27928_5_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram30_run0.bind (run row27928Orientation.signs 18 0xb294b274b983b472b4914291942042b7b386b186b274b983b653b253b472b49194a042b7))).map Grid.toRows)
private def box27928_5_gram30_run32 : Option (Grid 12) := box27928_5_gram30_run32Rows.map Grid.ofRows
private theorem box27928_5_gram30_run32_eq : (box27928_5_gram30_run0.bind (run row27928Orientation.signs 18 0xb294b274b983b472b4914291942042b7b386b186b274b983b653b253b472b49194a042b7)) = box27928_5_gram30_run32 := by decide +kernel

private theorem box27928_5_gram30_run : box27928_5_gram28_right.bind (run row27928Orientation.signs 50 0xb294b274b983b472b4914291942042b7b386b186b274b983b653b253b472b49194a042b7b486b386b186b983b283b653849164914291409194a0b386b6534091532194a0b398b983a06252613210b398a2962196b165b953869182916091956192616031) = box27928_5_gram30_run32 :=
  run_from_eq row27928Orientation.signs 32 18 0xb294b274b983b472b4914291942042b7b386b186b274b983b653b253b472b49194a042b7b486b386b186b983b283b653849164914291409194a0b386b6534091532194a0b398b983a06252613210b398a2962196b165b953869182916091956192616031 box27928_5_gram30_run0_eq (box27928_5_gram30_run32_eq)

def box27928_5_gram30 : Tree 12 := .close 50 0xb294b274b983b472b4914291942042b7b386b186b274b983b653b253b472b49194a042b7b486b386b186b983b283b653849164914291409194a0b386b6534091532194a0b398b983a06252613210b398a2962196b165b953869182916091956192616031
private theorem box27928_5_gram30_checked : box27928_5_gram30.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box27928_5_gram30_run (by decide +kernel)

def box27928_5_gram28 : Tree 12 := .split 26 0x846364919521219084a994a09083a0628091a29690836083a09180918193a06286914391a2916091926152619431903160212190 1 6 (104598348019436) box27928_5_gram29 box27928_5_gram30
private theorem box27928_5_gram28_checked : box27928_5_gram28.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram27_left = true :=
  Tree.checkToFrom_split_eq box27928_5_gram28_run box27928_5_gram28_left_eq box27928_5_gram28_right_eq box27928_5_gram29_checked box27928_5_gram30_checked

private def box27928_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram27_right.bind (run row27928Orientation.signs 32 0x4287874284b742b7b486b6858764b283b4728472764286918491649182914291852194a0219042b7b486b386b685b2839083b463526361928472a0628691849164914391829142913291409194a0219063a9a296b386a386b685809140918561436192613261b2518621852194a0219063a990838463526361926092a06286916491a391439182913291a09180914091926194a021908410a296a196a3869083a19261926092a06280919261862160212190a29621968193a2918291926190312190))).map Grid.toRows)
private def box27928_5_gram31_run0 : Option (Grid 12) := box27928_5_gram31_run0Rows.map Grid.ofRows
private theorem box27928_5_gram31_run0_eq : (box27928_5_gram27_right.bind (run row27928Orientation.signs 32 0x4287874284b742b7b486b6858764b283b4728472764286918491649182914291852194a0219042b7b486b386b685b2839083b463526361928472a0628691849164914391829142913291409194a0219063a9a296b386a386b685809140918561436192613261b2518621852194a0219063a990838463526361926092a06286916491a391439182913291a09180914091926194a021908410a296a196a3869083a19261926092a06280919261862160212190a29621968193a2918291926190312190)) = box27928_5_gram31_run0 := by decide +kernel

private def box27928_5_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram31_run0.bind (run row27928Orientation.signs 32 0x4287874284b742b7b486b6858764b283b4728472764286918491649182914291852194a0219042b7b486b386b685b2839083b463526361928472a0628691849164914391829142913291409194a0219063a9a296b386a386b685809140918561436192613261b2518621852194a0219063a990838463526361926092a06286916491))).map Grid.toRows)
private def box27928_5_gram31_run32 : Option (Grid 12) := box27928_5_gram31_run32Rows.map Grid.ofRows
private theorem box27928_5_gram31_run32_eq : (box27928_5_gram31_run0.bind (run row27928Orientation.signs 32 0x4287874284b742b7b486b6858764b283b4728472764286918491649182914291852194a0219042b7b486b386b685b2839083b463526361928472a0628691849164914391829142913291409194a0219063a9a296b386a386b685809140918561436192613261b2518621852194a0219063a990838463526361926092a06286916491)) = box27928_5_gram31_run32 := by decide +kernel

private def box27928_5_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram31_run32.bind (run row27928Orientation.signs 32 0x4287874284b742b7b486b6858764b283b4728472764286918491649182914291852194a0219042b7b486b386b685b2839083b463526361928472a062869184916491))).map Grid.toRows)
private def box27928_5_gram31_run64 : Option (Grid 12) := box27928_5_gram31_run64Rows.map Grid.ofRows
private theorem box27928_5_gram31_run64_eq : (box27928_5_gram31_run32.bind (run row27928Orientation.signs 32 0x4287874284b742b7b486b6858764b283b4728472764286918491649182914291852194a0219042b7b486b386b685b2839083b463526361928472a062869184916491)) = box27928_5_gram31_run64 := by decide +kernel

private def box27928_5_gram31_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram31_run64.bind (run row27928Orientation.signs 1 0x4287))).map Grid.toRows)
private def box27928_5_gram31_run96 : Option (Grid 12) := box27928_5_gram31_run96Rows.map Grid.ofRows
private theorem box27928_5_gram31_run96_eq : (box27928_5_gram31_run64.bind (run row27928Orientation.signs 1 0x4287)) = box27928_5_gram31_run96 := by decide +kernel

private theorem box27928_5_gram31_run : box27928_5_gram27_right.bind (run row27928Orientation.signs 97 0x4287874284b742b7b486b6858764b283b4728472764286918491649182914291852194a0219042b7b486b386b685b2839083b463526361928472a0628691849164914391829142913291409194a0219063a9a296b386a386b685809140918561436192613261b2518621852194a0219063a990838463526361926092a06286916491a391439182913291a09180914091926194a021908410a296a196a3869083a19261926092a06280919261862160212190a29621968193a2918291926190312190) = box27928_5_gram31_run96 :=
  run_from_eq row27928Orientation.signs 32 65 0x4287874284b742b7b486b6858764b283b4728472764286918491649182914291852194a0219042b7b486b386b685b2839083b463526361928472a0628691849164914391829142913291409194a0219063a9a296b386a386b685809140918561436192613261b2518621852194a0219063a990838463526361926092a06286916491a391439182913291a09180914091926194a021908410a296a196a3869083a19261926092a06280919261862160212190a29621968193a2918291926190312190 box27928_5_gram31_run0_eq (run_from_eq row27928Orientation.signs 32 33 0x4287874284b742b7b486b6858764b283b4728472764286918491649182914291852194a0219042b7b486b386b685b2839083b463526361928472a0628691849164914391829142913291409194a0219063a9a296b386a386b685809140918561436192613261b2518621852194a0219063a990838463526361926092a06286916491 box27928_5_gram31_run32_eq (run_from_eq row27928Orientation.signs 32 1 0x4287874284b742b7b486b6858764b283b4728472764286918491649182914291852194a0219042b7b486b386b685b2839083b463526361928472a062869184916491 box27928_5_gram31_run64_eq (box27928_5_gram31_run96_eq)))

def box27928_5_gram31 : Tree 12 := .close 97 0x4287874284b742b7b486b6858764b283b4728472764286918491649182914291852194a0219042b7b486b386b685b2839083b463526361928472a0628691849164914391829142913291409194a0219063a9a296b386a386b685809140918561436192613261b2518621852194a0219063a990838463526361926092a06286916491a391439182913291a09180914091926194a021908410a296a196a3869083a19261926092a06280919261862160212190a29621968193a2918291926190312190
private theorem box27928_5_gram31_checked : box27928_5_gram31.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram27_right = true :=
  Tree.checkToFrom_close_eq box27928_5_gram31_run (by decide +kernel)

def box27928_5_gram27 : Tree 12 := .split 2 0xa1968621 1 9 (42218413252049) box27928_5_gram28 box27928_5_gram31
private theorem box27928_5_gram27_checked : box27928_5_gram27.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram26_left = true :=
  Tree.checkToFrom_split_eq box27928_5_gram27_run box27928_5_gram27_left_eq box27928_5_gram27_right_eq box27928_5_gram28_checked box27928_5_gram31_checked

private def box27928_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram26_right.bind (run row27928Orientation.signs 32 0xb273b25373927382974282919261526142519741532194a054a0219081303210a596b386b685809385635263b653639261927182a0628632953285328691a291829154615261632153219021602150212190912092103210a19621966192916292615261))).map Grid.toRows)
private def box27928_5_gram32_run0 : Option (Grid 12) := box27928_5_gram32_run0Rows.map Grid.ofRows
private theorem box27928_5_gram32_run0_eq : (box27928_5_gram26_right.bind (run row27928Orientation.signs 32 0xb273b25373927382974282919261526142519741532194a054a0219081303210a596b386b685809385635263b653639261927182a0628632953285328691a291829154615261632153219021602150212190912092103210a19621966192916292615261)) = box27928_5_gram32_run0 := by decide +kernel

private def box27928_5_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram32_run0.bind (run row27928Orientation.signs 18 0xb273b25373927382974282919261526142519741532194a054a0219081303210a596b386))).map Grid.toRows)
private def box27928_5_gram32_run32 : Option (Grid 12) := box27928_5_gram32_run32Rows.map Grid.ofRows
private theorem box27928_5_gram32_run32_eq : (box27928_5_gram32_run0.bind (run row27928Orientation.signs 18 0xb273b25373927382974282919261526142519741532194a054a0219081303210a596b386)) = box27928_5_gram32_run32 := by decide +kernel

private theorem box27928_5_gram32_run : box27928_5_gram26_right.bind (run row27928Orientation.signs 50 0xb273b25373927382974282919261526142519741532194a054a0219081303210a596b386b685809385635263b653639261927182a0628632953285328691a291829154615261632153219021602150212190912092103210a19621966192916292615261) = box27928_5_gram32_run32 :=
  run_from_eq row27928Orientation.signs 32 18 0xb273b25373927382974282919261526142519741532194a054a0219081303210a596b386b685809385635263b653639261927182a0628632953285328691a291829154615261632153219021602150212190912092103210a19621966192916292615261 box27928_5_gram32_run0_eq (box27928_5_gram32_run32_eq)

def box27928_5_gram32 : Tree 12 := .close 50 0xb273b25373927382974282919261526142519741532194a054a0219081303210a596b386b685809385635263b653639261927182a0628632953285328691a291829154615261632153219021602150212190912092103210a19621966192916292615261
private theorem box27928_5_gram32_checked : box27928_5_gram32.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram26_right = true :=
  Tree.checkToFrom_close_eq box27928_5_gram32_run (by decide +kernel)

def box27928_5_gram26 : Tree 12 := .split 3 0x619282912190 1 6 (119916930332890) box27928_5_gram27 box27928_5_gram32
private theorem box27928_5_gram26_checked : box27928_5_gram26.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram25_left = true :=
  Tree.checkToFrom_split_eq box27928_5_gram26_run box27928_5_gram26_left_eq box27928_5_gram26_right_eq box27928_5_gram27_checked box27928_5_gram32_checked

private def box27928_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram25_right.bind (run row27928Orientation.signs 5 0x92102196916290312190))).map Grid.toRows)
private def box27928_5_gram33_run0 : Option (Grid 12) := box27928_5_gram33_run0Rows.map Grid.ofRows
private theorem box27928_5_gram33_run0_eq : (box27928_5_gram25_right.bind (run row27928Orientation.signs 5 0x92102196916290312190)) = box27928_5_gram33_run0 := by decide +kernel

private theorem box27928_5_gram33_run : box27928_5_gram25_right.bind (run row27928Orientation.signs 5 0x92102196916290312190) = box27928_5_gram33_run0 :=
  box27928_5_gram33_run0_eq

def box27928_5_gram33 : Tree 12 := .close 5 0x92102196916290312190
private theorem box27928_5_gram33_checked : box27928_5_gram33.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box27928_5_gram33_run (by decide +kernel)

def box27928_5_gram25 : Tree 12 := .split 3 0x91622190b165 1 9 (60928747110779) box27928_5_gram26 box27928_5_gram33
theorem box27928_5_gram25_checked : box27928_5_gram25.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27928_5_gram25_run box27928_5_gram25_left_eq box27928_5_gram25_right_eq box27928_5_gram26_checked box27928_5_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
