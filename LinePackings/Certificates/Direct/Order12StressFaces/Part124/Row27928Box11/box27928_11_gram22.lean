module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box11.Bounds

/-! # Gram checks for row 27928 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27928_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram2_right.bind (run row27928Orientation.signs 2 0x81939031))).map Grid.toRows)
private def box27928_11_gram22_run0 : Option (Grid 12) := box27928_11_gram22_run0Rows.map Grid.ofRows
private theorem box27928_11_gram22_run0_eq : (box27928_11_gram2_right.bind (run row27928Orientation.signs 2 0x81939031)) = box27928_11_gram22_run0 := by decide +kernel

private theorem box27928_11_gram22_run : box27928_11_gram2_right.bind (run row27928Orientation.signs 2 0x81939031) = box27928_11_gram22_run0 :=
  box27928_11_gram22_run0_eq

private def box27928_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram22_run0 0 0 1 6 (60236830485911) false).map Grid.toRows)
private def box27928_11_gram22_left : Option (Grid 12) := box27928_11_gram22_leftRows.map Grid.ofRows
private theorem box27928_11_gram22_left_eq : splitChild? row27928Orientation.signs box27928_11_gram22_run0 0 0 1 6 (60236830485911) false = box27928_11_gram22_left := by decide +kernel

private def box27928_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram22_run0 0 0 1 6 (60236830485911) true).map Grid.toRows)
private def box27928_11_gram22_right : Option (Grid 12) := box27928_11_gram22_rightRows.map Grid.ofRows
private theorem box27928_11_gram22_right_eq : splitChild? row27928Orientation.signs box27928_11_gram22_run0 0 0 1 6 (60236830485911) true = box27928_11_gram22_right := by decide +kernel

private theorem box27928_11_gram23_run : box27928_11_gram22_left.bind (run row27928Orientation.signs 0 0x0) = box27928_11_gram22_left :=
  run_from_zero row27928Orientation.signs 0 box27928_11_gram22_left

private def box27928_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram22_left 0 0 1 9 (94172143994236) false).map Grid.toRows)
private def box27928_11_gram23_left : Option (Grid 12) := box27928_11_gram23_leftRows.map Grid.ofRows
private theorem box27928_11_gram23_left_eq : splitChild? row27928Orientation.signs box27928_11_gram22_left 0 0 1 9 (94172143994236) false = box27928_11_gram23_left := by decide +kernel

private def box27928_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram22_left 0 0 1 9 (94172143994236) true).map Grid.toRows)
private def box27928_11_gram23_right : Option (Grid 12) := box27928_11_gram23_rightRows.map Grid.ofRows
private theorem box27928_11_gram23_right_eq : splitChild? row27928Orientation.signs box27928_11_gram22_left 0 0 1 9 (94172143994236) true = box27928_11_gram23_right := by decide +kernel

private def box27928_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram23_left.bind (run row27928Orientation.signs 17 0x84934391409194a094a18691a091a08185312190a196a0968193b083809160919031))).map Grid.toRows)
private def box27928_11_gram24_run0 : Option (Grid 12) := box27928_11_gram24_run0Rows.map Grid.ofRows
private theorem box27928_11_gram24_run0_eq : (box27928_11_gram23_left.bind (run row27928Orientation.signs 17 0x84934391409194a094a18691a091a08185312190a196a0968193b083809160919031)) = box27928_11_gram24_run0 := by decide +kernel

private theorem box27928_11_gram24_run : box27928_11_gram23_left.bind (run row27928Orientation.signs 17 0x84934391409194a094a18691a091a08185312190a196a0968193b083809160919031) = box27928_11_gram24_run0 :=
  box27928_11_gram24_run0_eq

private def box27928_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram24_run0 0 0 1 6 (42866400445504) false).map Grid.toRows)
private def box27928_11_gram24_left : Option (Grid 12) := box27928_11_gram24_leftRows.map Grid.ofRows
private theorem box27928_11_gram24_left_eq : splitChild? row27928Orientation.signs box27928_11_gram24_run0 0 0 1 6 (42866400445504) false = box27928_11_gram24_left := by decide +kernel

private def box27928_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram24_run0 0 0 1 6 (42866400445504) true).map Grid.toRows)
private def box27928_11_gram24_right : Option (Grid 12) := box27928_11_gram24_rightRows.map Grid.ofRows
private theorem box27928_11_gram24_right_eq : splitChild? row27928Orientation.signs box27928_11_gram24_run0 0 0 1 6 (42866400445504) true = box27928_11_gram24_right := by decide +kernel

private def box27928_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram24_left.bind (run row27928Orientation.signs 32 0x642042b7b283b4726491b4909420b39842b7b0a5b274b983b283ba90b4904290ba40b9403210b39842b7a596b98394a0b490b9409510b398b065b983b2833291409182615061602194a021903210b398ba86b986b685b983b653a0914091856153619261603194a02190b398a196b986b685b653a06286916391a2916091409195618561536192616351602194a0))).map Grid.toRows)
private def box27928_11_gram25_run0 : Option (Grid 12) := box27928_11_gram25_run0Rows.map Grid.ofRows
private theorem box27928_11_gram25_run0_eq : (box27928_11_gram24_left.bind (run row27928Orientation.signs 32 0x642042b7b283b4726491b4909420b39842b7b0a5b274b983b283ba90b4904290ba40b9403210b39842b7a596b98394a0b490b9409510b398b065b983b2833291409182615061602194a021903210b398ba86b986b685b983b653a0914091856153619261603194a02190b398a196b986b685b653a06286916391a2916091409195618561536192616351602194a0)) = box27928_11_gram25_run0 := by decide +kernel

private def box27928_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram25_run0.bind (run row27928Orientation.signs 32 0x642042b7b283b4726491b4909420b39842b7b0a5b274b983b283ba90b4904290ba40b9403210b39842b7a596b98394a0b490b9409510b398b065b983b2833291409182615061602194a021903210))).map Grid.toRows)
private def box27928_11_gram25_run32 : Option (Grid 12) := box27928_11_gram25_run32Rows.map Grid.ofRows
private theorem box27928_11_gram25_run32_eq : (box27928_11_gram25_run0.bind (run row27928Orientation.signs 32 0x642042b7b283b4726491b4909420b39842b7b0a5b274b983b283ba90b4904290ba40b9403210b39842b7a596b98394a0b490b9409510b398b065b983b2833291409182615061602194a021903210)) = box27928_11_gram25_run32 := by decide +kernel

private def box27928_11_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram25_run32.bind (run row27928Orientation.signs 7 0x642042b7b283b4726491b4909420))).map Grid.toRows)
private def box27928_11_gram25_run64 : Option (Grid 12) := box27928_11_gram25_run64Rows.map Grid.ofRows
private theorem box27928_11_gram25_run64_eq : (box27928_11_gram25_run32.bind (run row27928Orientation.signs 7 0x642042b7b283b4726491b4909420)) = box27928_11_gram25_run64 := by decide +kernel

private theorem box27928_11_gram25_run : box27928_11_gram24_left.bind (run row27928Orientation.signs 71 0x642042b7b283b4726491b4909420b39842b7b0a5b274b983b283ba90b4904290ba40b9403210b39842b7a596b98394a0b490b9409510b398b065b983b2833291409182615061602194a021903210b398ba86b986b685b983b653a0914091856153619261603194a02190b398a196b986b685b653a06286916391a2916091409195618561536192616351602194a0) = box27928_11_gram25_run64 :=
  run_from_eq row27928Orientation.signs 32 39 0x642042b7b283b4726491b4909420b39842b7b0a5b274b983b283ba90b4904290ba40b9403210b39842b7a596b98394a0b490b9409510b398b065b983b2833291409182615061602194a021903210b398ba86b986b685b983b653a0914091856153619261603194a02190b398a196b986b685b653a06286916391a2916091409195618561536192616351602194a0 box27928_11_gram25_run0_eq (run_from_eq row27928Orientation.signs 32 7 0x642042b7b283b4726491b4909420b39842b7b0a5b274b983b283ba90b4904290ba40b9403210b39842b7a596b98394a0b490b9409510b398b065b983b2833291409182615061602194a021903210 box27928_11_gram25_run32_eq (box27928_11_gram25_run64_eq))

def box27928_11_gram25 : Tree 12 := .close 71 0x642042b7b283b4726491b4909420b39842b7b0a5b274b983b283ba90b4904290ba40b9403210b39842b7a596b98394a0b490b9409510b398b065b983b2833291409182615061602194a021903210b398ba86b986b685b983b653a0914091856153619261603194a02190b398a196b986b685b653a06286916391a2916091409195618561536192616351602194a0
private theorem box27928_11_gram25_checked : box27928_11_gram25.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box27928_11_gram25_run (by decide +kernel)

private def box27928_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram24_right.bind (run row27928Orientation.signs 14 0x94a0a062a2964091926194a02190a062a291609140919261603194a0))).map Grid.toRows)
private def box27928_11_gram26_run0 : Option (Grid 12) := box27928_11_gram26_run0Rows.map Grid.ofRows
private theorem box27928_11_gram26_run0_eq : (box27928_11_gram24_right.bind (run row27928Orientation.signs 14 0x94a0a062a2964091926194a02190a062a291609140919261603194a0)) = box27928_11_gram26_run0 := by decide +kernel

private theorem box27928_11_gram26_run : box27928_11_gram24_right.bind (run row27928Orientation.signs 14 0x94a0a062a2964091926194a02190a062a291609140919261603194a0) = box27928_11_gram26_run0 :=
  box27928_11_gram26_run0_eq

private def box27928_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram26_run0 0 0 1 9 (83414134815657) false).map Grid.toRows)
private def box27928_11_gram26_left : Option (Grid 12) := box27928_11_gram26_leftRows.map Grid.ofRows
private theorem box27928_11_gram26_left_eq : splitChild? row27928Orientation.signs box27928_11_gram26_run0 0 0 1 9 (83414134815657) false = box27928_11_gram26_left := by decide +kernel

private def box27928_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram26_run0 0 0 1 9 (83414134815657) true).map Grid.toRows)
private def box27928_11_gram26_right : Option (Grid 12) := box27928_11_gram26_rightRows.map Grid.ofRows
private theorem box27928_11_gram26_right_eq : splitChild? row27928Orientation.signs box27928_11_gram26_run0 0 0 1 9 (83414134815657) true = box27928_11_gram26_right := by decide +kernel

private def box27928_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram26_left.bind (run row27928Orientation.signs 32 0x82748472874284914291948184b78764847276428732849164914291826194a0b4902190b9403210b0a57364b9837382764286916491439142913291a09140919261826150617341ba2194a0219071403210b398a296a196ba86b9868193b182a0628691639143918291609140919261b25190312190))).map Grid.toRows)
private def box27928_11_gram27_run0 : Option (Grid 12) := box27928_11_gram27_run0Rows.map Grid.ofRows
private theorem box27928_11_gram27_run0_eq : (box27928_11_gram26_left.bind (run row27928Orientation.signs 32 0x82748472874284914291948184b78764847276428732849164914291826194a0b4902190b9403210b0a57364b9837382764286916491439142913291a09140919261826150617341ba2194a0219071403210b398a296a196ba86b9868193b182a0628691639143918291609140919261b25190312190)) = box27928_11_gram27_run0 := by decide +kernel

private def box27928_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram27_run0.bind (run row27928Orientation.signs 27 0x82748472874284914291948184b78764847276428732849164914291826194a0b4902190b9403210b0a57364b9837382764286916491))).map Grid.toRows)
private def box27928_11_gram27_run32 : Option (Grid 12) := box27928_11_gram27_run32Rows.map Grid.ofRows
private theorem box27928_11_gram27_run32_eq : (box27928_11_gram27_run0.bind (run row27928Orientation.signs 27 0x82748472874284914291948184b78764847276428732849164914291826194a0b4902190b9403210b0a57364b9837382764286916491)) = box27928_11_gram27_run32 := by decide +kernel

private theorem box27928_11_gram27_run : box27928_11_gram26_left.bind (run row27928Orientation.signs 59 0x82748472874284914291948184b78764847276428732849164914291826194a0b4902190b9403210b0a57364b9837382764286916491439142913291a09140919261826150617341ba2194a0219071403210b398a296a196ba86b9868193b182a0628691639143918291609140919261b25190312190) = box27928_11_gram27_run32 :=
  run_from_eq row27928Orientation.signs 32 27 0x82748472874284914291948184b78764847276428732849164914291826194a0b4902190b9403210b0a57364b9837382764286916491439142913291a09140919261826150617341ba2194a0219071403210b398a296a196ba86b9868193b182a0628691639143918291609140919261b25190312190 box27928_11_gram27_run0_eq (box27928_11_gram27_run32_eq)

def box27928_11_gram27 : Tree 12 := .close 59 0x82748472874284914291948184b78764847276428732849164914291826194a0b4902190b9403210b0a57364b9837382764286916491439142913291a09140919261826150617341ba2194a0219071403210b398a296a196ba86b9868193b182a0628691639143918291609140919261b25190312190
private theorem box27928_11_gram27_checked : box27928_11_gram27.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram26_left = true :=
  Tree.checkToFrom_close_eq box27928_11_gram27_run (by decide +kernel)

private def box27928_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram26_right.bind (run row27928Orientation.signs 32 0x642042878742873284918291429140919261826194a021903210736473828472a062764286916491439182914291a0919261826194a021903210a296a196819373627642869164914291329160914091926190312190))).map Grid.toRows)
private def box27928_11_gram28_run0 : Option (Grid 12) := box27928_11_gram28_run0Rows.map Grid.ofRows
private theorem box27928_11_gram28_run0_eq : (box27928_11_gram26_right.bind (run row27928Orientation.signs 32 0x642042878742873284918291429140919261826194a021903210736473828472a062764286916491439182914291a0919261826194a021903210a296a196819373627642869164914291329160914091926190312190)) = box27928_11_gram28_run0 := by decide +kernel

private def box27928_11_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram28_run0.bind (run row27928Orientation.signs 11 0x642042878742873284918291429140919261826194a0))).map Grid.toRows)
private def box27928_11_gram28_run32 : Option (Grid 12) := box27928_11_gram28_run32Rows.map Grid.ofRows
private theorem box27928_11_gram28_run32_eq : (box27928_11_gram28_run0.bind (run row27928Orientation.signs 11 0x642042878742873284918291429140919261826194a0)) = box27928_11_gram28_run32 := by decide +kernel

private theorem box27928_11_gram28_run : box27928_11_gram26_right.bind (run row27928Orientation.signs 43 0x642042878742873284918291429140919261826194a021903210736473828472a062764286916491439182914291a0919261826194a021903210a296a196819373627642869164914291329160914091926190312190) = box27928_11_gram28_run32 :=
  run_from_eq row27928Orientation.signs 32 11 0x642042878742873284918291429140919261826194a021903210736473828472a062764286916491439182914291a0919261826194a021903210a296a196819373627642869164914291329160914091926190312190 box27928_11_gram28_run0_eq (box27928_11_gram28_run32_eq)

def box27928_11_gram28 : Tree 12 := .close 43 0x642042878742873284918291429140919261826194a021903210736473828472a062764286916491439182914291a0919261826194a021903210a296a196819373627642869164914291329160914091926190312190
private theorem box27928_11_gram28_checked : box27928_11_gram28.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box27928_11_gram28_run (by decide +kernel)

def box27928_11_gram26 : Tree 12 := .split 14 0x94a0a062a2964091926194a02190a062a291609140919261603194a0 1 9 (83414134815657) box27928_11_gram27 box27928_11_gram28
private theorem box27928_11_gram26_checked : box27928_11_gram26.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box27928_11_gram26_run box27928_11_gram26_left_eq box27928_11_gram26_right_eq box27928_11_gram27_checked box27928_11_gram28_checked

def box27928_11_gram24 : Tree 12 := .split 17 0x84934391409194a094a18691a091a08185312190a196a0968193b083809160919031 1 6 (42866400445504) box27928_11_gram25 box27928_11_gram26
private theorem box27928_11_gram24_checked : box27928_11_gram24.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box27928_11_gram24_run box27928_11_gram24_left_eq box27928_11_gram24_right_eq box27928_11_gram25_checked box27928_11_gram26_checked

private def box27928_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram23_right.bind (run row27928Orientation.signs 11 0xa091a0812190a196a096819380916091903160212190))).map Grid.toRows)
private def box27928_11_gram29_run0 : Option (Grid 12) := box27928_11_gram29_run0Rows.map Grid.ofRows
private theorem box27928_11_gram29_run0_eq : (box27928_11_gram23_right.bind (run row27928Orientation.signs 11 0xa091a0812190a196a096819380916091903160212190)) = box27928_11_gram29_run0 := by decide +kernel

private theorem box27928_11_gram29_run : box27928_11_gram23_right.bind (run row27928Orientation.signs 11 0xa091a0812190a196a096819380916091903160212190) = box27928_11_gram29_run0 :=
  box27928_11_gram29_run0_eq

private def box27928_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram29_run0 0 0 1 6 (42866400445504) false).map Grid.toRows)
private def box27928_11_gram29_left : Option (Grid 12) := box27928_11_gram29_leftRows.map Grid.ofRows
private theorem box27928_11_gram29_left_eq : splitChild? row27928Orientation.signs box27928_11_gram29_run0 0 0 1 6 (42866400445504) false = box27928_11_gram29_left := by decide +kernel

private def box27928_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram29_run0 0 0 1 6 (42866400445504) true).map Grid.toRows)
private def box27928_11_gram29_right : Option (Grid 12) := box27928_11_gram29_rightRows.map Grid.ofRows
private theorem box27928_11_gram29_right_eq : splitChild? row27928Orientation.signs box27928_11_gram29_run0 0 0 1 6 (42866400445504) true = box27928_11_gram29_right := by decide +kernel

private def box27928_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram29_left.bind (run row27928Orientation.signs 20 0x439194a09520a062409150616031602194a0a296a196a0626391a291546153619261526163516031))).map Grid.toRows)
private def box27928_11_gram30_run0 : Option (Grid 12) := box27928_11_gram30_run0Rows.map Grid.ofRows
private theorem box27928_11_gram30_run0_eq : (box27928_11_gram29_left.bind (run row27928Orientation.signs 20 0x439194a09520a062409150616031602194a0a296a196a0626391a291546153619261526163516031)) = box27928_11_gram30_run0 := by decide +kernel

private theorem box27928_11_gram30_run : box27928_11_gram29_left.bind (run row27928Orientation.signs 20 0x439194a09520a062409150616031602194a0a296a196a0626391a291546153619261526163516031) = box27928_11_gram30_run0 :=
  box27928_11_gram30_run0_eq

private def box27928_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram30_run0 0 0 1 9 (104930153172815) false).map Grid.toRows)
private def box27928_11_gram30_left : Option (Grid 12) := box27928_11_gram30_leftRows.map Grid.ofRows
private theorem box27928_11_gram30_left_eq : splitChild? row27928Orientation.signs box27928_11_gram30_run0 0 0 1 9 (104930153172815) false = box27928_11_gram30_left := by decide +kernel

private def box27928_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram30_run0 0 0 1 9 (104930153172815) true).map Grid.toRows)
private def box27928_11_gram30_right : Option (Grid 12) := box27928_11_gram30_rightRows.map Grid.ofRows
private theorem box27928_11_gram30_right_eq : splitChild? row27928Orientation.signs box27928_11_gram30_run0 0 0 1 9 (104930153172815) true = box27928_11_gram30_right := by decide +kernel

private def box27928_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram30_left.bind (run row27928Orientation.signs 5 0x10656193635161936391))).map Grid.toRows)
private def box27928_11_gram31_run0 : Option (Grid 12) := box27928_11_gram31_run0Rows.map Grid.ofRows
private theorem box27928_11_gram31_run0_eq : (box27928_11_gram30_left.bind (run row27928Orientation.signs 5 0x10656193635161936391)) = box27928_11_gram31_run0 := by decide +kernel

private theorem box27928_11_gram31_run : box27928_11_gram30_left.bind (run row27928Orientation.signs 5 0x10656193635161936391) = box27928_11_gram31_run0 :=
  box27928_11_gram31_run0_eq

def box27928_11_gram31 : Tree 12 := .close 5 0x10656193635161936391
private theorem box27928_11_gram31_checked : box27928_11_gram31.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram30_left = true :=
  Tree.checkToFrom_close_eq box27928_11_gram31_run (by decide +kernel)

private def box27928_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram30_right.bind (run row27928Orientation.signs 12 0x916363a9a396a386a395869361938691a391639195415431))).map Grid.toRows)
private def box27928_11_gram32_run0 : Option (Grid 12) := box27928_11_gram32_run0Rows.map Grid.ofRows
private theorem box27928_11_gram32_run0_eq : (box27928_11_gram30_right.bind (run row27928Orientation.signs 12 0x916363a9a396a386a395869361938691a391639195415431)) = box27928_11_gram32_run0 := by decide +kernel

private theorem box27928_11_gram32_run : box27928_11_gram30_right.bind (run row27928Orientation.signs 12 0x916363a9a396a386a395869361938691a391639195415431) = box27928_11_gram32_run0 :=
  box27928_11_gram32_run0_eq

def box27928_11_gram32 : Tree 12 := .close 12 0x916363a9a396a386a395869361938691a391639195415431
private theorem box27928_11_gram32_checked : box27928_11_gram32.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box27928_11_gram32_run (by decide +kernel)

def box27928_11_gram30 : Tree 12 := .split 20 0x439194a09520a062409150616031602194a0a296a196a0626391a291546153619261526163516031 1 9 (104930153172815) box27928_11_gram31 box27928_11_gram32
private theorem box27928_11_gram30_checked : box27928_11_gram30.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram29_left = true :=
  Tree.checkToFrom_split_eq box27928_11_gram30_run box27928_11_gram30_left_eq box27928_11_gram30_right_eq box27928_11_gram31_checked box27928_11_gram32_checked

private def box27928_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram29_right.bind (run row27928Orientation.signs 22 0x94a073203210a2968493a0624391329140919261603194a02190a296a196a06286916391a291926152616031))).map Grid.toRows)
private def box27928_11_gram33_run0 : Option (Grid 12) := box27928_11_gram33_run0Rows.map Grid.ofRows
private theorem box27928_11_gram33_run0_eq : (box27928_11_gram29_right.bind (run row27928Orientation.signs 22 0x94a073203210a2968493a0624391329140919261603194a02190a296a196a06286916391a291926152616031)) = box27928_11_gram33_run0 := by decide +kernel

private theorem box27928_11_gram33_run : box27928_11_gram29_right.bind (run row27928Orientation.signs 22 0x94a073203210a2968493a0624391329140919261603194a02190a296a196a06286916391a291926152616031) = box27928_11_gram33_run0 :=
  box27928_11_gram33_run0_eq

private def box27928_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram33_run0 0 0 1 9 (104930153172815) false).map Grid.toRows)
private def box27928_11_gram33_left : Option (Grid 12) := box27928_11_gram33_leftRows.map Grid.ofRows
private theorem box27928_11_gram33_left_eq : splitChild? row27928Orientation.signs box27928_11_gram33_run0 0 0 1 9 (104930153172815) false = box27928_11_gram33_left := by decide +kernel

private def box27928_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram33_run0 0 0 1 9 (104930153172815) true).map Grid.toRows)
private def box27928_11_gram33_right : Option (Grid 12) := box27928_11_gram33_rightRows.map Grid.ofRows
private theorem box27928_11_gram33_right_eq : splitChild? row27928Orientation.signs box27928_11_gram33_run0 0 0 1 9 (104930153172815) true = box27928_11_gram33_right := by decide +kernel

private def box27928_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram33_left.bind (run row27928Orientation.signs 31 0x942042878732849182914291329140919261826194a021903210736481937382a0627642869164916391439182914291a091609140919261826190312190))).map Grid.toRows)
private def box27928_11_gram34_run0 : Option (Grid 12) := box27928_11_gram34_run0Rows.map Grid.ofRows
private theorem box27928_11_gram34_run0_eq : (box27928_11_gram33_left.bind (run row27928Orientation.signs 31 0x942042878732849182914291329140919261826194a021903210736481937382a0627642869164916391439182914291a091609140919261826190312190)) = box27928_11_gram34_run0 := by decide +kernel

private theorem box27928_11_gram34_run : box27928_11_gram33_left.bind (run row27928Orientation.signs 31 0x942042878732849182914291329140919261826194a021903210736481937382a0627642869164916391439182914291a091609140919261826190312190) = box27928_11_gram34_run0 :=
  box27928_11_gram34_run0_eq

def box27928_11_gram34 : Tree 12 := .close 31 0x942042878732849182914291329140919261826194a021903210736481937382a0627642869164916391439182914291a091609140919261826190312190
private theorem box27928_11_gram34_checked : box27928_11_gram34.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram33_left = true :=
  Tree.checkToFrom_close_eq box27928_11_gram34_run (by decide +kernel)

private def box27928_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram33_right.bind (run row27928Orientation.signs 32 0x9480942084b74287b48284728742873284918291429132918091846192618261b451b251543194a0219073648193b182a0627642869164916391439182914291409194619261b25190312190))).map Grid.toRows)
private def box27928_11_gram35_run0 : Option (Grid 12) := box27928_11_gram35_run0Rows.map Grid.ofRows
private theorem box27928_11_gram35_run0_eq : (box27928_11_gram33_right.bind (run row27928Orientation.signs 32 0x9480942084b74287b48284728742873284918291429132918091846192618261b451b251543194a0219073648193b182a0627642869164916391439182914291409194619261b25190312190)) = box27928_11_gram35_run0 := by decide +kernel

private def box27928_11_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram35_run0.bind (run row27928Orientation.signs 6 0x9480942084b74287b4828472))).map Grid.toRows)
private def box27928_11_gram35_run32 : Option (Grid 12) := box27928_11_gram35_run32Rows.map Grid.ofRows
private theorem box27928_11_gram35_run32_eq : (box27928_11_gram35_run0.bind (run row27928Orientation.signs 6 0x9480942084b74287b4828472)) = box27928_11_gram35_run32 := by decide +kernel

private theorem box27928_11_gram35_run : box27928_11_gram33_right.bind (run row27928Orientation.signs 38 0x9480942084b74287b48284728742873284918291429132918091846192618261b451b251543194a0219073648193b182a0627642869164916391439182914291409194619261b25190312190) = box27928_11_gram35_run32 :=
  run_from_eq row27928Orientation.signs 32 6 0x9480942084b74287b48284728742873284918291429132918091846192618261b451b251543194a0219073648193b182a0627642869164916391439182914291409194619261b25190312190 box27928_11_gram35_run0_eq (box27928_11_gram35_run32_eq)

def box27928_11_gram35 : Tree 12 := .close 38 0x9480942084b74287b48284728742873284918291429132918091846192618261b451b251543194a0219073648193b182a0627642869164916391439182914291409194619261b25190312190
private theorem box27928_11_gram35_checked : box27928_11_gram35.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram33_right = true :=
  Tree.checkToFrom_close_eq box27928_11_gram35_run (by decide +kernel)

def box27928_11_gram33 : Tree 12 := .split 22 0x94a073203210a2968493a0624391329140919261603194a02190a296a196a06286916391a291926152616031 1 9 (104930153172815) box27928_11_gram34 box27928_11_gram35
private theorem box27928_11_gram33_checked : box27928_11_gram33.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram29_right = true :=
  Tree.checkToFrom_split_eq box27928_11_gram33_run box27928_11_gram33_left_eq box27928_11_gram33_right_eq box27928_11_gram34_checked box27928_11_gram35_checked

def box27928_11_gram29 : Tree 12 := .split 11 0xa091a0812190a196a096819380916091903160212190 1 6 (42866400445504) box27928_11_gram30 box27928_11_gram33
private theorem box27928_11_gram29_checked : box27928_11_gram29.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box27928_11_gram29_run box27928_11_gram29_left_eq box27928_11_gram29_right_eq box27928_11_gram30_checked box27928_11_gram33_checked

def box27928_11_gram23 : Tree 12 := .split 0 0x0 1 9 (94172143994236) box27928_11_gram24 box27928_11_gram29
private theorem box27928_11_gram23_checked : box27928_11_gram23.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box27928_11_gram23_run box27928_11_gram23_left_eq box27928_11_gram23_right_eq box27928_11_gram24_checked box27928_11_gram29_checked

private def box27928_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram22_right.bind (run row27928Orientation.signs 2 0xa1966031))).map Grid.toRows)
private def box27928_11_gram36_run0 : Option (Grid 12) := box27928_11_gram36_run0Rows.map Grid.ofRows
private theorem box27928_11_gram36_run0_eq : (box27928_11_gram22_right.bind (run row27928Orientation.signs 2 0xa1966031)) = box27928_11_gram36_run0 := by decide +kernel

private theorem box27928_11_gram36_run : box27928_11_gram22_right.bind (run row27928Orientation.signs 2 0xa1966031) = box27928_11_gram36_run0 :=
  box27928_11_gram36_run0_eq

private def box27928_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram36_run0 0 0 1 9 (94172143994236) false).map Grid.toRows)
private def box27928_11_gram36_left : Option (Grid 12) := box27928_11_gram36_leftRows.map Grid.ofRows
private theorem box27928_11_gram36_left_eq : splitChild? row27928Orientation.signs box27928_11_gram36_run0 0 0 1 9 (94172143994236) false = box27928_11_gram36_left := by decide +kernel

private def box27928_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram36_run0 0 0 1 9 (94172143994236) true).map Grid.toRows)
private def box27928_11_gram36_right : Option (Grid 12) := box27928_11_gram36_rightRows.map Grid.ofRows
private theorem box27928_11_gram36_right_eq : splitChild? row27928Orientation.signs box27928_11_gram36_run0 0 0 1 9 (94172143994236) true = box27928_11_gram36_right := by decide +kernel

private def box27928_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram36_left.bind (run row27928Orientation.signs 16 0x8493439194a0a062a091a081a02160212190a296a196a2918091926190312190))).map Grid.toRows)
private def box27928_11_gram37_run0 : Option (Grid 12) := box27928_11_gram37_run0Rows.map Grid.ofRows
private theorem box27928_11_gram37_run0_eq : (box27928_11_gram36_left.bind (run row27928Orientation.signs 16 0x8493439194a0a062a091a081a02160212190a296a196a2918091926190312190)) = box27928_11_gram37_run0 := by decide +kernel

private theorem box27928_11_gram37_run : box27928_11_gram36_left.bind (run row27928Orientation.signs 16 0x8493439194a0a062a091a081a02160212190a296a196a2918091926190312190) = box27928_11_gram37_run0 :=
  box27928_11_gram37_run0_eq

private def box27928_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram37_run0 0 0 1 6 (77607260526317) false).map Grid.toRows)
private def box27928_11_gram37_left : Option (Grid 12) := box27928_11_gram37_leftRows.map Grid.ofRows
private theorem box27928_11_gram37_left_eq : splitChild? row27928Orientation.signs box27928_11_gram37_run0 0 0 1 6 (77607260526317) false = box27928_11_gram37_left := by decide +kernel

private def box27928_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram37_run0 0 0 1 6 (77607260526317) true).map Grid.toRows)
private def box27928_11_gram37_right : Option (Grid 12) := box27928_11_gram37_rightRows.map Grid.ofRows
private theorem box27928_11_gram37_right_eq : splitChild? row27928Orientation.signs box27928_11_gram37_run0 0 0 1 6 (77607260526317) true = box27928_11_gram37_right := by decide +kernel

private def box27928_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram37_left.bind (run row27928Orientation.signs 14 0x94a073a4a762a062a3914391409194a0a296a196a062436192616031))).map Grid.toRows)
private def box27928_11_gram38_run0 : Option (Grid 12) := box27928_11_gram38_run0Rows.map Grid.ofRows
private theorem box27928_11_gram38_run0_eq : (box27928_11_gram37_left.bind (run row27928Orientation.signs 14 0x94a073a4a762a062a3914391409194a0a296a196a062436192616031)) = box27928_11_gram38_run0 := by decide +kernel

private theorem box27928_11_gram38_run : box27928_11_gram37_left.bind (run row27928Orientation.signs 14 0x94a073a4a762a062a3914391409194a0a296a196a062436192616031) = box27928_11_gram38_run0 :=
  box27928_11_gram38_run0_eq

private def box27928_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram38_run0 0 0 1 9 (83414134815657) false).map Grid.toRows)
private def box27928_11_gram38_left : Option (Grid 12) := box27928_11_gram38_leftRows.map Grid.ofRows
private theorem box27928_11_gram38_left_eq : splitChild? row27928Orientation.signs box27928_11_gram38_run0 0 0 1 9 (83414134815657) false = box27928_11_gram38_left := by decide +kernel

private def box27928_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram38_run0 0 0 1 9 (83414134815657) true).map Grid.toRows)
private def box27928_11_gram38_right : Option (Grid 12) := box27928_11_gram38_rightRows.map Grid.ofRows
private theorem box27928_11_gram38_right_eq : splitChild? row27928Orientation.signs box27928_11_gram38_run0 0 0 1 9 (83414134815657) true = box27928_11_gram38_right := by decide +kernel

private def box27928_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram38_left.bind (run row27928Orientation.signs 30 0x428782748472874287328491829142919261326194a02190736481937382a0627642649163914391829142913291a091609140919261326190312190))).map Grid.toRows)
private def box27928_11_gram39_run0 : Option (Grid 12) := box27928_11_gram39_run0Rows.map Grid.ofRows
private theorem box27928_11_gram39_run0_eq : (box27928_11_gram38_left.bind (run row27928Orientation.signs 30 0x428782748472874287328491829142919261326194a02190736481937382a0627642649163914391829142913291a091609140919261326190312190)) = box27928_11_gram39_run0 := by decide +kernel

private theorem box27928_11_gram39_run : box27928_11_gram38_left.bind (run row27928Orientation.signs 30 0x428782748472874287328491829142919261326194a02190736481937382a0627642649163914391829142913291a091609140919261326190312190) = box27928_11_gram39_run0 :=
  box27928_11_gram39_run0_eq

def box27928_11_gram39 : Tree 12 := .close 30 0x428782748472874287328491829142919261326194a02190736481937382a0627642649163914391829142913291a091609140919261326190312190
private theorem box27928_11_gram39_checked : box27928_11_gram39.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram38_left = true :=
  Tree.checkToFrom_close_eq box27928_11_gram39_run (by decide +kernel)

private def box27928_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram38_right.bind (run row27928Orientation.signs 25 0x827484728742873284918291429132919261326194a0219073648193a0627642649163914291609140919461926190312190))).map Grid.toRows)
private def box27928_11_gram40_run0 : Option (Grid 12) := box27928_11_gram40_run0Rows.map Grid.ofRows
private theorem box27928_11_gram40_run0_eq : (box27928_11_gram38_right.bind (run row27928Orientation.signs 25 0x827484728742873284918291429132919261326194a0219073648193a0627642649163914291609140919461926190312190)) = box27928_11_gram40_run0 := by decide +kernel

private theorem box27928_11_gram40_run : box27928_11_gram38_right.bind (run row27928Orientation.signs 25 0x827484728742873284918291429132919261326194a0219073648193a0627642649163914291609140919461926190312190) = box27928_11_gram40_run0 :=
  box27928_11_gram40_run0_eq

def box27928_11_gram40 : Tree 12 := .close 25 0x827484728742873284918291429132919261326194a0219073648193a0627642649163914291609140919461926190312190
private theorem box27928_11_gram40_checked : box27928_11_gram40.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram38_right = true :=
  Tree.checkToFrom_close_eq box27928_11_gram40_run (by decide +kernel)

def box27928_11_gram38 : Tree 12 := .split 14 0x94a073a4a762a062a3914391409194a0a296a196a062436192616031 1 9 (83414134815657) box27928_11_gram39 box27928_11_gram40
private theorem box27928_11_gram38_checked : box27928_11_gram38.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram37_left = true :=
  Tree.checkToFrom_split_eq box27928_11_gram38_run box27928_11_gram38_left_eq box27928_11_gram38_right_eq box27928_11_gram39_checked box27928_11_gram40_checked

private def box27928_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram37_right.bind (run row27928Orientation.signs 2 0x91202196))).map Grid.toRows)
private def box27928_11_gram41_run0 : Option (Grid 12) := box27928_11_gram41_run0Rows.map Grid.ofRows
private theorem box27928_11_gram41_run0_eq : (box27928_11_gram37_right.bind (run row27928Orientation.signs 2 0x91202196)) = box27928_11_gram41_run0 := by decide +kernel

private theorem box27928_11_gram41_run : box27928_11_gram37_right.bind (run row27928Orientation.signs 2 0x91202196) = box27928_11_gram41_run0 :=
  box27928_11_gram41_run0_eq

def box27928_11_gram41 : Tree 12 := .close 2 0x91202196
private theorem box27928_11_gram41_checked : box27928_11_gram41.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box27928_11_gram41_run (by decide +kernel)

def box27928_11_gram37 : Tree 12 := .split 16 0x8493439194a0a062a091a081a02160212190a296a196a2918091926190312190 1 6 (77607260526317) box27928_11_gram38 box27928_11_gram41
private theorem box27928_11_gram37_checked : box27928_11_gram37.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box27928_11_gram37_run box27928_11_gram37_left_eq box27928_11_gram37_right_eq box27928_11_gram38_checked box27928_11_gram41_checked

private def box27928_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram36_right.bind (run row27928Orientation.signs 5 0x91209210219690312190))).map Grid.toRows)
private def box27928_11_gram42_run0 : Option (Grid 12) := box27928_11_gram42_run0Rows.map Grid.ofRows
private theorem box27928_11_gram42_run0_eq : (box27928_11_gram36_right.bind (run row27928Orientation.signs 5 0x91209210219690312190)) = box27928_11_gram42_run0 := by decide +kernel

private theorem box27928_11_gram42_run : box27928_11_gram36_right.bind (run row27928Orientation.signs 5 0x91209210219690312190) = box27928_11_gram42_run0 :=
  box27928_11_gram42_run0_eq

def box27928_11_gram42 : Tree 12 := .close 5 0x91209210219690312190
private theorem box27928_11_gram42_checked : box27928_11_gram42.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box27928_11_gram42_run (by decide +kernel)

def box27928_11_gram36 : Tree 12 := .split 2 0xa1966031 1 9 (94172143994236) box27928_11_gram37 box27928_11_gram42
private theorem box27928_11_gram36_checked : box27928_11_gram36.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box27928_11_gram36_run box27928_11_gram36_left_eq box27928_11_gram36_right_eq box27928_11_gram37_checked box27928_11_gram42_checked

def box27928_11_gram22 : Tree 12 := .split 2 0x81939031 1 6 (60236830485911) box27928_11_gram23 box27928_11_gram36
theorem box27928_11_gram22_checked : box27928_11_gram22.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27928_11_gram22_run box27928_11_gram22_left_eq box27928_11_gram22_right_eq box27928_11_gram23_checked box27928_11_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
