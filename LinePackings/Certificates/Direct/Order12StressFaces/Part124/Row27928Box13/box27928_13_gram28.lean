module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box13.Bounds

/-! # Gram checks for row 27928 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27928_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram2_right.bind (run row27928Orientation.signs 2 0x81939031))).map Grid.toRows)
private def box27928_13_gram28_run0 : Option (Grid 12) := box27928_13_gram28_run0Rows.map Grid.ofRows
private theorem box27928_13_gram28_run0_eq : (box27928_13_gram2_right.bind (run row27928Orientation.signs 2 0x81939031)) = box27928_13_gram28_run0 := by decide +kernel

private theorem box27928_13_gram28_run : box27928_13_gram2_right.bind (run row27928Orientation.signs 2 0x81939031) = box27928_13_gram28_run0 :=
  box27928_13_gram28_run0_eq

private def box27928_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram28_run0 0 0 1 6 (62315754889900) false).map Grid.toRows)
private def box27928_13_gram28_left : Option (Grid 12) := box27928_13_gram28_leftRows.map Grid.ofRows
private theorem box27928_13_gram28_left_eq : splitChild? row27928Orientation.signs box27928_13_gram28_run0 0 0 1 6 (62315754889900) false = box27928_13_gram28_left := by decide +kernel

private def box27928_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram28_run0 0 0 1 6 (62315754889900) true).map Grid.toRows)
private def box27928_13_gram28_right : Option (Grid 12) := box27928_13_gram28_rightRows.map Grid.ofRows
private theorem box27928_13_gram28_right_eq : splitChild? row27928Orientation.signs box27928_13_gram28_run0 0 0 1 6 (62315754889900) true = box27928_13_gram28_right := by decide +kernel

private def box27928_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram28_left.bind (run row27928Orientation.signs 1 0x6031))).map Grid.toRows)
private def box27928_13_gram29_run0 : Option (Grid 12) := box27928_13_gram29_run0Rows.map Grid.ofRows
private theorem box27928_13_gram29_run0_eq : (box27928_13_gram28_left.bind (run row27928Orientation.signs 1 0x6031)) = box27928_13_gram29_run0 := by decide +kernel

private theorem box27928_13_gram29_run : box27928_13_gram28_left.bind (run row27928Orientation.signs 1 0x6031) = box27928_13_gram29_run0 :=
  box27928_13_gram29_run0_eq

private def box27928_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram29_run0 0 0 1 9 (94777452432205) false).map Grid.toRows)
private def box27928_13_gram29_left : Option (Grid 12) := box27928_13_gram29_leftRows.map Grid.ofRows
private theorem box27928_13_gram29_left_eq : splitChild? row27928Orientation.signs box27928_13_gram29_run0 0 0 1 9 (94777452432205) false = box27928_13_gram29_left := by decide +kernel

private def box27928_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram29_run0 0 0 1 9 (94777452432205) true).map Grid.toRows)
private def box27928_13_gram29_right : Option (Grid 12) := box27928_13_gram29_rightRows.map Grid.ofRows
private theorem box27928_13_gram29_right_eq : splitChild? row27928Orientation.signs box27928_13_gram29_run0 0 0 1 9 (94777452432205) true = box27928_13_gram29_right := by decide +kernel

private def box27928_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram29_left.bind (run row27928Orientation.signs 6 0x2190a1968193b08380919031))).map Grid.toRows)
private def box27928_13_gram30_run0 : Option (Grid 12) := box27928_13_gram30_run0Rows.map Grid.ofRows
private theorem box27928_13_gram30_run0_eq : (box27928_13_gram29_left.bind (run row27928Orientation.signs 6 0x2190a1968193b08380919031)) = box27928_13_gram30_run0 := by decide +kernel

private theorem box27928_13_gram30_run : box27928_13_gram29_left.bind (run row27928Orientation.signs 6 0x2190a1968193b08380919031) = box27928_13_gram30_run0 :=
  box27928_13_gram30_run0_eq

private def box27928_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram30_run0 0 0 1 6 (44999023496114) false).map Grid.toRows)
private def box27928_13_gram30_left : Option (Grid 12) := box27928_13_gram30_leftRows.map Grid.ofRows
private theorem box27928_13_gram30_left_eq : splitChild? row27928Orientation.signs box27928_13_gram30_run0 0 0 1 6 (44999023496114) false = box27928_13_gram30_left := by decide +kernel

private def box27928_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram30_run0 0 0 1 6 (44999023496114) true).map Grid.toRows)
private def box27928_13_gram30_right : Option (Grid 12) := box27928_13_gram30_rightRows.map Grid.ofRows
private theorem box27928_13_gram30_right_eq : splitChild? row27928Orientation.signs box27928_13_gram30_run0 0 0 1 6 (44999023496114) true = box27928_13_gram30_right := by decide +kernel

private def box27928_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram30_left.bind (run row27928Orientation.signs 32 0xb398b983b051b940b39842b7b165b274b983b051b490b940b698b398b165b983b653b051b940b398b0a5b165b983ba40b940b698b398b0a5b983ba90b398ba96b983ba40b9403210b698b398b98394a0b49042902190b940b398b065b98340919261602194a02190b940b398b986b065b9834091b621602194a04091b398ba86b986a586b65394a1a0918561536192615061a0316031a196869163917361))).map Grid.toRows)
private def box27928_13_gram31_run0 : Option (Grid 12) := box27928_13_gram31_run0Rows.map Grid.ofRows
private theorem box27928_13_gram31_run0_eq : (box27928_13_gram30_left.bind (run row27928Orientation.signs 32 0xb398b983b051b940b39842b7b165b274b983b051b490b940b698b398b165b983b653b051b940b398b0a5b165b983ba40b940b698b398b0a5b983ba90b398ba96b983ba40b9403210b698b398b98394a0b49042902190b940b398b065b98340919261602194a02190b940b398b986b065b9834091b621602194a04091b398ba86b986a586b65394a1a0918561536192615061a0316031a196869163917361)) = box27928_13_gram31_run0 := by decide +kernel

private def box27928_13_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram31_run0.bind (run row27928Orientation.signs 32 0xb398b983b051b940b39842b7b165b274b983b051b490b940b698b398b165b983b653b051b940b398b0a5b165b983ba40b940b698b398b0a5b983ba90b398ba96b983ba40b9403210b698b398b98394a0b49042902190b940b398b065b983))).map Grid.toRows)
private def box27928_13_gram31_run32 : Option (Grid 12) := box27928_13_gram31_run32Rows.map Grid.ofRows
private theorem box27928_13_gram31_run32_eq : (box27928_13_gram31_run0.bind (run row27928Orientation.signs 32 0xb398b983b051b940b39842b7b165b274b983b051b490b940b698b398b165b983b653b051b940b398b0a5b165b983ba40b940b698b398b0a5b983ba90b398ba96b983ba40b9403210b698b398b98394a0b49042902190b940b398b065b983)) = box27928_13_gram31_run32 := by decide +kernel

private def box27928_13_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram31_run32.bind (run row27928Orientation.signs 15 0xb398b983b051b940b39842b7b165b274b983b051b490b940b698b398b165))).map Grid.toRows)
private def box27928_13_gram31_run64 : Option (Grid 12) := box27928_13_gram31_run64Rows.map Grid.ofRows
private theorem box27928_13_gram31_run64_eq : (box27928_13_gram31_run32.bind (run row27928Orientation.signs 15 0xb398b983b051b940b39842b7b165b274b983b051b490b940b698b398b165)) = box27928_13_gram31_run64 := by decide +kernel

private theorem box27928_13_gram31_run : box27928_13_gram30_left.bind (run row27928Orientation.signs 79 0xb398b983b051b940b39842b7b165b274b983b051b490b940b698b398b165b983b653b051b940b398b0a5b165b983ba40b940b698b398b0a5b983ba90b398ba96b983ba40b9403210b698b398b98394a0b49042902190b940b398b065b98340919261602194a02190b940b398b986b065b9834091b621602194a04091b398ba86b986a586b65394a1a0918561536192615061a0316031a196869163917361) = box27928_13_gram31_run64 :=
  run_from_eq row27928Orientation.signs 32 47 0xb398b983b051b940b39842b7b165b274b983b051b490b940b698b398b165b983b653b051b940b398b0a5b165b983ba40b940b698b398b0a5b983ba90b398ba96b983ba40b9403210b698b398b98394a0b49042902190b940b398b065b98340919261602194a02190b940b398b986b065b9834091b621602194a04091b398ba86b986a586b65394a1a0918561536192615061a0316031a196869163917361 box27928_13_gram31_run0_eq (run_from_eq row27928Orientation.signs 32 15 0xb398b983b051b940b39842b7b165b274b983b051b490b940b698b398b165b983b653b051b940b398b0a5b165b983ba40b940b698b398b0a5b983ba90b398ba96b983ba40b9403210b698b398b98394a0b49042902190b940b398b065b983 box27928_13_gram31_run32_eq (box27928_13_gram31_run64_eq))

private def box27928_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram31_run64 0 0 1 9 (84261837383849) false).map Grid.toRows)
private def box27928_13_gram31_left : Option (Grid 12) := box27928_13_gram31_leftRows.map Grid.ofRows
private theorem box27928_13_gram31_left_eq : splitChild? row27928Orientation.signs box27928_13_gram31_run64 0 0 1 9 (84261837383849) false = box27928_13_gram31_left := by decide +kernel

private def box27928_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram31_run64 0 0 1 9 (84261837383849) true).map Grid.toRows)
private def box27928_13_gram31_right : Option (Grid 12) := box27928_13_gram31_rightRows.map Grid.ofRows
private theorem box27928_13_gram31_right_eq : splitChild? row27928Orientation.signs box27928_13_gram31_run64 0 0 1 9 (84261837383849) true = box27928_13_gram31_right := by decide +kernel

private def box27928_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram31_left.bind (run row27928Orientation.signs 10 0x642042b7b283649182913291609140919261b490))).map Grid.toRows)
private def box27928_13_gram32_run0 : Option (Grid 12) := box27928_13_gram32_run0Rows.map Grid.ofRows
private theorem box27928_13_gram32_run0_eq : (box27928_13_gram31_left.bind (run row27928Orientation.signs 10 0x642042b7b283649182913291609140919261b490)) = box27928_13_gram32_run0 := by decide +kernel

private theorem box27928_13_gram32_run : box27928_13_gram31_left.bind (run row27928Orientation.signs 10 0x642042b7b283649182913291609140919261b490) = box27928_13_gram32_run0 :=
  box27928_13_gram32_run0_eq

def box27928_13_gram32 : Tree 12 := .close 10 0x642042b7b283649182913291609140919261b490
private theorem box27928_13_gram32_checked : box27928_13_gram32.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram31_left = true :=
  Tree.checkToFrom_close_eq box27928_13_gram32_run (by decide +kernel)

private def box27928_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram31_right.bind (run row27928Orientation.signs 28 0x8472874287328491829182618421429021909240942042b773648193b28373627642869164914391429132914091926182619031b4902190))).map Grid.toRows)
private def box27928_13_gram33_run0 : Option (Grid 12) := box27928_13_gram33_run0Rows.map Grid.ofRows
private theorem box27928_13_gram33_run0_eq : (box27928_13_gram31_right.bind (run row27928Orientation.signs 28 0x8472874287328491829182618421429021909240942042b773648193b28373627642869164914391429132914091926182619031b4902190)) = box27928_13_gram33_run0 := by decide +kernel

private theorem box27928_13_gram33_run : box27928_13_gram31_right.bind (run row27928Orientation.signs 28 0x8472874287328491829182618421429021909240942042b773648193b28373627642869164914391429132914091926182619031b4902190) = box27928_13_gram33_run0 :=
  box27928_13_gram33_run0_eq

def box27928_13_gram33 : Tree 12 := .close 28 0x8472874287328491829182618421429021909240942042b773648193b28373627642869164914391429132914091926182619031b4902190
private theorem box27928_13_gram33_checked : box27928_13_gram33.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box27928_13_gram33_run (by decide +kernel)

def box27928_13_gram31 : Tree 12 := .split 79 0xb398b983b051b940b39842b7b165b274b983b051b490b940b698b398b165b983b653b051b940b398b0a5b165b983ba40b940b698b398b0a5b983ba90b398ba96b983ba40b9403210b698b398b98394a0b49042902190b940b398b065b98340919261602194a02190b940b398b986b065b9834091b621602194a04091b398ba86b986a586b65394a1a0918561536192615061a0316031a196869163917361 1 9 (84261837383849) box27928_13_gram32 box27928_13_gram33
private theorem box27928_13_gram31_checked : box27928_13_gram31.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box27928_13_gram31_run box27928_13_gram31_left_eq box27928_13_gram31_right_eq box27928_13_gram32_checked box27928_13_gram33_checked

private def box27928_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram30_right.bind (run row27928Orientation.signs 18 0x94a0a296a0624091926152612190a296849394a143a1a391a1968691a291609192616031))).map Grid.toRows)
private def box27928_13_gram34_run0 : Option (Grid 12) := box27928_13_gram34_run0Rows.map Grid.ofRows
private theorem box27928_13_gram34_run0_eq : (box27928_13_gram30_right.bind (run row27928Orientation.signs 18 0x94a0a296a0624091926152612190a296849394a143a1a391a1968691a291609192616031)) = box27928_13_gram34_run0 := by decide +kernel

private theorem box27928_13_gram34_run : box27928_13_gram30_right.bind (run row27928Orientation.signs 18 0x94a0a296a0624091926152612190a296849394a143a1a391a1968691a291609192616031) = box27928_13_gram34_run0 :=
  box27928_13_gram34_run0_eq

private def box27928_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram34_run0 0 0 1 9 (84261837383849) false).map Grid.toRows)
private def box27928_13_gram34_left : Option (Grid 12) := box27928_13_gram34_leftRows.map Grid.ofRows
private theorem box27928_13_gram34_left_eq : splitChild? row27928Orientation.signs box27928_13_gram34_run0 0 0 1 9 (84261837383849) false = box27928_13_gram34_left := by decide +kernel

private def box27928_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram34_run0 0 0 1 9 (84261837383849) true).map Grid.toRows)
private def box27928_13_gram34_right : Option (Grid 12) := box27928_13_gram34_rightRows.map Grid.ofRows
private theorem box27928_13_gram34_right_eq : splitChild? row27928Orientation.signs box27928_13_gram34_run0 0 0 1 9 (84261837383849) true = box27928_13_gram34_right := by decide +kernel

private def box27928_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram34_left.bind (run row27928Orientation.signs 32 0xb472429194b0b490b290942042b7b274b074b983b28370927082b051b49097b8b398b198b098b983873294a0b9403210b3987364b98373827642649143914291329140918261b05194a02190b9403210b386b0a5b685b653b18273627642869164914291a091809140918561926182615061b251ba21532194a02190b398a596a296a196ba86b9868193b083b182a06286916391829132918091609140919561926182615261b251903195212190))).map Grid.toRows)
private def box27928_13_gram35_run0 : Option (Grid 12) := box27928_13_gram35_run0Rows.map Grid.ofRows
private theorem box27928_13_gram35_run0_eq : (box27928_13_gram34_left.bind (run row27928Orientation.signs 32 0xb472429194b0b490b290942042b7b274b074b983b28370927082b051b49097b8b398b198b098b983873294a0b9403210b3987364b98373827642649143914291329140918261b05194a02190b9403210b386b0a5b685b653b18273627642869164914291a091809140918561926182615061b251ba21532194a02190b398a596a296a196ba86b9868193b083b182a06286916391829132918091609140919561926182615261b251903195212190)) = box27928_13_gram35_run0 := by decide +kernel

private def box27928_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram35_run0.bind (run row27928Orientation.signs 32 0xb472429194b0b490b290942042b7b274b074b983b28370927082b051b49097b8b398b198b098b983873294a0b9403210b3987364b98373827642649143914291329140918261b05194a02190b9403210b386b0a5b685b653b18273627642869164914291a0918091409185619261))).map Grid.toRows)
private def box27928_13_gram35_run32 : Option (Grid 12) := box27928_13_gram35_run32Rows.map Grid.ofRows
private theorem box27928_13_gram35_run32_eq : (box27928_13_gram35_run0.bind (run row27928Orientation.signs 32 0xb472429194b0b490b290942042b7b274b074b983b28370927082b051b49097b8b398b198b098b983873294a0b9403210b3987364b98373827642649143914291329140918261b05194a02190b9403210b386b0a5b685b653b18273627642869164914291a0918091409185619261)) = box27928_13_gram35_run32 := by decide +kernel

private def box27928_13_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram35_run32.bind (run row27928Orientation.signs 23 0xb472429194b0b490b290942042b7b274b074b983b28370927082b051b49097b8b398b198b098b983873294a0b940))).map Grid.toRows)
private def box27928_13_gram35_run64 : Option (Grid 12) := box27928_13_gram35_run64Rows.map Grid.ofRows
private theorem box27928_13_gram35_run64_eq : (box27928_13_gram35_run32.bind (run row27928Orientation.signs 23 0xb472429194b0b490b290942042b7b274b074b983b28370927082b051b49097b8b398b198b098b983873294a0b940)) = box27928_13_gram35_run64 := by decide +kernel

private theorem box27928_13_gram35_run : box27928_13_gram34_left.bind (run row27928Orientation.signs 87 0xb472429194b0b490b290942042b7b274b074b983b28370927082b051b49097b8b398b198b098b983873294a0b9403210b3987364b98373827642649143914291329140918261b05194a02190b9403210b386b0a5b685b653b18273627642869164914291a091809140918561926182615061b251ba21532194a02190b398a596a296a196ba86b9868193b083b182a06286916391829132918091609140919561926182615261b251903195212190) = box27928_13_gram35_run64 :=
  run_from_eq row27928Orientation.signs 32 55 0xb472429194b0b490b290942042b7b274b074b983b28370927082b051b49097b8b398b198b098b983873294a0b9403210b3987364b98373827642649143914291329140918261b05194a02190b9403210b386b0a5b685b653b18273627642869164914291a091809140918561926182615061b251ba21532194a02190b398a596a296a196ba86b9868193b083b182a06286916391829132918091609140919561926182615261b251903195212190 box27928_13_gram35_run0_eq (run_from_eq row27928Orientation.signs 32 23 0xb472429194b0b490b290942042b7b274b074b983b28370927082b051b49097b8b398b198b098b983873294a0b9403210b3987364b98373827642649143914291329140918261b05194a02190b9403210b386b0a5b685b653b18273627642869164914291a0918091409185619261 box27928_13_gram35_run32_eq (box27928_13_gram35_run64_eq))

def box27928_13_gram35 : Tree 12 := .close 87 0xb472429194b0b490b290942042b7b274b074b983b28370927082b051b49097b8b398b198b098b983873294a0b9403210b3987364b98373827642649143914291329140918261b05194a02190b9403210b386b0a5b685b653b18273627642869164914291a091809140918561926182615061b251ba21532194a02190b398a596a296a196ba86b9868193b083b182a06286916391829132918091609140919561926182615261b251903195212190
private theorem box27928_13_gram35_checked : box27928_13_gram35.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box27928_13_gram35_run (by decide +kernel)

private def box27928_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram34_right.bind (run row27928Orientation.signs 32 0x642042878491829140919481872194a0219084b7716471637182a0628742764287328491649182914291409184619261826194a0b49021903210a2967364b983b3827382b0827362a0627642869164914391829142913291a09180914091926182613261b25194a02190a296a1968193b083b182a06286916391809160914091926182615261b25190312190))).map Grid.toRows)
private def box27928_13_gram36_run0 : Option (Grid 12) := box27928_13_gram36_run0Rows.map Grid.ofRows
private theorem box27928_13_gram36_run0_eq : (box27928_13_gram34_right.bind (run row27928Orientation.signs 32 0x642042878491829140919481872194a0219084b7716471637182a0628742764287328491649182914291409184619261826194a0b49021903210a2967364b983b3827382b0827362a0627642869164914391829142913291a09180914091926182613261b25194a02190a296a1968193b083b182a06286916391809160914091926182615261b25190312190)) = box27928_13_gram36_run0 := by decide +kernel

private def box27928_13_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram36_run0.bind (run row27928Orientation.signs 32 0x642042878491829140919481872194a0219084b7716471637182a0628742764287328491649182914291409184619261826194a0b49021903210a2967364b983b3827382b0827362a0627642))).map Grid.toRows)
private def box27928_13_gram36_run32 : Option (Grid 12) := box27928_13_gram36_run32Rows.map Grid.ofRows
private theorem box27928_13_gram36_run32_eq : (box27928_13_gram36_run0.bind (run row27928Orientation.signs 32 0x642042878491829140919481872194a0219084b7716471637182a0628742764287328491649182914291409184619261826194a0b49021903210a2967364b983b3827382b0827362a0627642)) = box27928_13_gram36_run32 := by decide +kernel

private def box27928_13_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram36_run32.bind (run row27928Orientation.signs 6 0x642042878491829140919481))).map Grid.toRows)
private def box27928_13_gram36_run64 : Option (Grid 12) := box27928_13_gram36_run64Rows.map Grid.ofRows
private theorem box27928_13_gram36_run64_eq : (box27928_13_gram36_run32.bind (run row27928Orientation.signs 6 0x642042878491829140919481)) = box27928_13_gram36_run64 := by decide +kernel

private theorem box27928_13_gram36_run : box27928_13_gram34_right.bind (run row27928Orientation.signs 70 0x642042878491829140919481872194a0219084b7716471637182a0628742764287328491649182914291409184619261826194a0b49021903210a2967364b983b3827382b0827362a0627642869164914391829142913291a09180914091926182613261b25194a02190a296a1968193b083b182a06286916391809160914091926182615261b25190312190) = box27928_13_gram36_run64 :=
  run_from_eq row27928Orientation.signs 32 38 0x642042878491829140919481872194a0219084b7716471637182a0628742764287328491649182914291409184619261826194a0b49021903210a2967364b983b3827382b0827362a0627642869164914391829142913291a09180914091926182613261b25194a02190a296a1968193b083b182a06286916391809160914091926182615261b25190312190 box27928_13_gram36_run0_eq (run_from_eq row27928Orientation.signs 32 6 0x642042878491829140919481872194a0219084b7716471637182a0628742764287328491649182914291409184619261826194a0b49021903210a2967364b983b3827382b0827362a0627642 box27928_13_gram36_run32_eq (box27928_13_gram36_run64_eq))

def box27928_13_gram36 : Tree 12 := .close 70 0x642042878491829140919481872194a0219084b7716471637182a0628742764287328491649182914291409184619261826194a0b49021903210a2967364b983b3827382b0827362a0627642869164914391829142913291a09180914091926182613261b25194a02190a296a1968193b083b182a06286916391809160914091926182615261b25190312190
private theorem box27928_13_gram36_checked : box27928_13_gram36.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box27928_13_gram36_run (by decide +kernel)

def box27928_13_gram34 : Tree 12 := .split 18 0x94a0a296a0624091926152612190a296849394a143a1a391a1968691a291609192616031 1 9 (84261837383849) box27928_13_gram35 box27928_13_gram36
private theorem box27928_13_gram34_checked : box27928_13_gram34.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box27928_13_gram34_run box27928_13_gram34_left_eq box27928_13_gram34_right_eq box27928_13_gram35_checked box27928_13_gram36_checked

def box27928_13_gram30 : Tree 12 := .split 6 0x2190a1968193b08380919031 1 6 (44999023496114) box27928_13_gram31 box27928_13_gram34
private theorem box27928_13_gram30_checked : box27928_13_gram30.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box27928_13_gram30_run box27928_13_gram30_left_eq box27928_13_gram30_right_eq box27928_13_gram31_checked box27928_13_gram34_checked

private def box27928_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram29_right.bind (run row27928Orientation.signs 8 0xa091a0812190a196a096819380919031))).map Grid.toRows)
private def box27928_13_gram37_run0 : Option (Grid 12) := box27928_13_gram37_run0Rows.map Grid.ofRows
private theorem box27928_13_gram37_run0_eq : (box27928_13_gram29_right.bind (run row27928Orientation.signs 8 0xa091a0812190a196a096819380919031)) = box27928_13_gram37_run0 := by decide +kernel

private theorem box27928_13_gram37_run : box27928_13_gram29_right.bind (run row27928Orientation.signs 8 0xa091a0812190a196a096819380919031) = box27928_13_gram37_run0 :=
  box27928_13_gram37_run0_eq

private def box27928_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram37_run0 0 0 1 6 (44999023496114) false).map Grid.toRows)
private def box27928_13_gram37_left : Option (Grid 12) := box27928_13_gram37_leftRows.map Grid.ofRows
private theorem box27928_13_gram37_left_eq : splitChild? row27928Orientation.signs box27928_13_gram37_run0 0 0 1 6 (44999023496114) false = box27928_13_gram37_left := by decide +kernel

private def box27928_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram37_run0 0 0 1 6 (44999023496114) true).map Grid.toRows)
private def box27928_13_gram37_right : Option (Grid 12) := box27928_13_gram37_rightRows.map Grid.ofRows
private theorem box27928_13_gram37_right_eq : splitChild? row27928Orientation.signs box27928_13_gram37_run0 0 0 1 6 (44999023496114) true = box27928_13_gram37_right := by decide +kernel

private def box27928_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram37_left.bind (run row27928Orientation.signs 31 0x926194a021909520a2968493a06243914091926150616031602194a0529021909520a296a0626391a2916091956154617361436192615261506160316021))).map Grid.toRows)
private def box27928_13_gram38_run0 : Option (Grid 12) := box27928_13_gram38_run0Rows.map Grid.ofRows
private theorem box27928_13_gram38_run0_eq : (box27928_13_gram37_left.bind (run row27928Orientation.signs 31 0x926194a021909520a2968493a06243914091926150616031602194a0529021909520a296a0626391a2916091956154617361436192615261506160316021)) = box27928_13_gram38_run0 := by decide +kernel

private theorem box27928_13_gram38_run : box27928_13_gram37_left.bind (run row27928Orientation.signs 31 0x926194a021909520a2968493a06243914091926150616031602194a0529021909520a296a0626391a2916091956154617361436192615261506160316021) = box27928_13_gram38_run0 :=
  box27928_13_gram38_run0_eq

private def box27928_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram38_run0 0 0 1 9 (105293067480561) false).map Grid.toRows)
private def box27928_13_gram38_left : Option (Grid 12) := box27928_13_gram38_leftRows.map Grid.ofRows
private theorem box27928_13_gram38_left_eq : splitChild? row27928Orientation.signs box27928_13_gram38_run0 0 0 1 9 (105293067480561) false = box27928_13_gram38_left := by decide +kernel

private def box27928_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram38_run0 0 0 1 9 (105293067480561) true).map Grid.toRows)
private def box27928_13_gram38_right : Option (Grid 12) := box27928_13_gram38_rightRows.map Grid.ofRows
private theorem box27928_13_gram38_right_eq : splitChild? row27928Orientation.signs box27928_13_gram38_run0 0 0 1 9 (105293067480561) true = box27928_13_gram38_right := by decide +kernel

private def box27928_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram38_left.bind (run row27928Orientation.signs 32 0x6420428784914091948164818761762194a084b7716471547182a06287327632753264918261b451543194a03210a29673647382b1827362a06276428691649143914291329192618261602194a021903210a2968193a06286916391609140919261b251903160212190))).map Grid.toRows)
private def box27928_13_gram39_run0 : Option (Grid 12) := box27928_13_gram39_run0Rows.map Grid.ofRows
private theorem box27928_13_gram39_run0_eq : (box27928_13_gram38_left.bind (run row27928Orientation.signs 32 0x6420428784914091948164818761762194a084b7716471547182a06287327632753264918261b451543194a03210a29673647382b1827362a06276428691649143914291329192618261602194a021903210a2968193a06286916391609140919261b251903160212190)) = box27928_13_gram39_run0 := by decide +kernel

private def box27928_13_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram39_run0.bind (run row27928Orientation.signs 21 0x6420428784914091948164818761762194a084b7716471547182a06287327632753264918261b4515431))).map Grid.toRows)
private def box27928_13_gram39_run32 : Option (Grid 12) := box27928_13_gram39_run32Rows.map Grid.ofRows
private theorem box27928_13_gram39_run32_eq : (box27928_13_gram39_run0.bind (run row27928Orientation.signs 21 0x6420428784914091948164818761762194a084b7716471547182a06287327632753264918261b4515431)) = box27928_13_gram39_run32 := by decide +kernel

private theorem box27928_13_gram39_run : box27928_13_gram38_left.bind (run row27928Orientation.signs 53 0x6420428784914091948164818761762194a084b7716471547182a06287327632753264918261b451543194a03210a29673647382b1827362a06276428691649143914291329192618261602194a021903210a2968193a06286916391609140919261b251903160212190) = box27928_13_gram39_run32 :=
  run_from_eq row27928Orientation.signs 32 21 0x6420428784914091948164818761762194a084b7716471547182a06287327632753264918261b451543194a03210a29673647382b1827362a06276428691649143914291329192618261602194a021903210a2968193a06286916391609140919261b251903160212190 box27928_13_gram39_run0_eq (box27928_13_gram39_run32_eq)

def box27928_13_gram39 : Tree 12 := .close 53 0x6420428784914091948164818761762194a084b7716471547182a06287327632753264918261b451543194a03210a29673647382b1827362a06276428691649143914291329192618261602194a021903210a2968193a06286916391609140919261b251903160212190
private theorem box27928_13_gram39_checked : box27928_13_gram39.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram38_left = true :=
  Tree.checkToFrom_close_eq box27928_13_gram39_run (by decide +kernel)

private def box27928_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram38_right.bind (run row27928Orientation.signs 32 0x9480942084b7428784918291409194818761762194a02130321084b77164715464a3a0628732763275324391829132918261b451435140515431602194a02130321060a9a296a386a395a0957364b182a062764286916491a39143918291429132918091536192615061b251405195415431602194a0219095207320a296a0958193b182a062639143918291329160914091956192615261b251903160212190))).map Grid.toRows)
private def box27928_13_gram40_run0 : Option (Grid 12) := box27928_13_gram40_run0Rows.map Grid.ofRows
private theorem box27928_13_gram40_run0_eq : (box27928_13_gram38_right.bind (run row27928Orientation.signs 32 0x9480942084b7428784918291409194818761762194a02130321084b77164715464a3a0628732763275324391829132918261b451435140515431602194a02130321060a9a296a386a395a0957364b182a062764286916491a39143918291429132918091536192615061b251405195415431602194a0219095207320a296a0958193b182a062639143918291329160914091956192615261b251903160212190)) = box27928_13_gram40_run0 := by decide +kernel

private def box27928_13_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram40_run0.bind (run row27928Orientation.signs 32 0x9480942084b7428784918291409194818761762194a02130321084b77164715464a3a0628732763275324391829132918261b451435140515431602194a02130321060a9a296a386a395a0957364b182a062764286916491a391439182914291))).map Grid.toRows)
private def box27928_13_gram40_run32 : Option (Grid 12) := box27928_13_gram40_run32Rows.map Grid.ofRows
private theorem box27928_13_gram40_run32_eq : (box27928_13_gram40_run0.bind (run row27928Orientation.signs 32 0x9480942084b7428784918291409194818761762194a02130321084b77164715464a3a0628732763275324391829132918261b451435140515431602194a02130321060a9a296a386a395a0957364b182a062764286916491a391439182914291)) = box27928_13_gram40_run32 := by decide +kernel

private def box27928_13_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram40_run32.bind (run row27928Orientation.signs 16 0x9480942084b7428784918291409194818761762194a02130321084b771647154))).map Grid.toRows)
private def box27928_13_gram40_run64 : Option (Grid 12) := box27928_13_gram40_run64Rows.map Grid.ofRows
private theorem box27928_13_gram40_run64_eq : (box27928_13_gram40_run32.bind (run row27928Orientation.signs 16 0x9480942084b7428784918291409194818761762194a02130321084b771647154)) = box27928_13_gram40_run64 := by decide +kernel

private theorem box27928_13_gram40_run : box27928_13_gram38_right.bind (run row27928Orientation.signs 80 0x9480942084b7428784918291409194818761762194a02130321084b77164715464a3a0628732763275324391829132918261b451435140515431602194a02130321060a9a296a386a395a0957364b182a062764286916491a39143918291429132918091536192615061b251405195415431602194a0219095207320a296a0958193b182a062639143918291329160914091956192615261b251903160212190) = box27928_13_gram40_run64 :=
  run_from_eq row27928Orientation.signs 32 48 0x9480942084b7428784918291409194818761762194a02130321084b77164715464a3a0628732763275324391829132918261b451435140515431602194a02130321060a9a296a386a395a0957364b182a062764286916491a39143918291429132918091536192615061b251405195415431602194a0219095207320a296a0958193b182a062639143918291329160914091956192615261b251903160212190 box27928_13_gram40_run0_eq (run_from_eq row27928Orientation.signs 32 16 0x9480942084b7428784918291409194818761762194a02130321084b77164715464a3a0628732763275324391829132918261b451435140515431602194a02130321060a9a296a386a395a0957364b182a062764286916491a391439182914291 box27928_13_gram40_run32_eq (box27928_13_gram40_run64_eq))

def box27928_13_gram40 : Tree 12 := .close 80 0x9480942084b7428784918291409194818761762194a02130321084b77164715464a3a0628732763275324391829132918261b451435140515431602194a02130321060a9a296a386a395a0957364b182a062764286916491a39143918291429132918091536192615061b251405195415431602194a0219095207320a296a0958193b182a062639143918291329160914091956192615261b251903160212190
private theorem box27928_13_gram40_checked : box27928_13_gram40.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box27928_13_gram40_run (by decide +kernel)

def box27928_13_gram38 : Tree 12 := .split 31 0x926194a021909520a2968493a06243914091926150616031602194a0529021909520a296a0626391a2916091956154617361436192615261506160316021 1 9 (105293067480561) box27928_13_gram39 box27928_13_gram40
private theorem box27928_13_gram38_checked : box27928_13_gram38.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box27928_13_gram38_run box27928_13_gram38_left_eq box27928_13_gram38_right_eq box27928_13_gram39_checked box27928_13_gram40_checked

private def box27928_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram37_right.bind (run row27928Orientation.signs 29 0xb18294a0a762a06273203210a29684934391829132914091926182615261b251603194a02190a196a06286916391a29160919461926152616031))).map Grid.toRows)
private def box27928_13_gram41_run0 : Option (Grid 12) := box27928_13_gram41_run0Rows.map Grid.ofRows
private theorem box27928_13_gram41_run0_eq : (box27928_13_gram37_right.bind (run row27928Orientation.signs 29 0xb18294a0a762a06273203210a29684934391829132914091926182615261b251603194a02190a196a06286916391a29160919461926152616031)) = box27928_13_gram41_run0 := by decide +kernel

private theorem box27928_13_gram41_run : box27928_13_gram37_right.bind (run row27928Orientation.signs 29 0xb18294a0a762a06273203210a29684934391829132914091926182615261b251603194a02190a196a06286916391a29160919461926152616031) = box27928_13_gram41_run0 :=
  box27928_13_gram41_run0_eq

private def box27928_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram41_run0 0 0 1 9 (105293067480561) false).map Grid.toRows)
private def box27928_13_gram41_left : Option (Grid 12) := box27928_13_gram41_leftRows.map Grid.ofRows
private theorem box27928_13_gram41_left_eq : splitChild? row27928Orientation.signs box27928_13_gram41_run0 0 0 1 9 (105293067480561) false = box27928_13_gram41_left := by decide +kernel

private def box27928_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram41_run0 0 0 1 9 (105293067480561) true).map Grid.toRows)
private def box27928_13_gram41_right : Option (Grid 12) := box27928_13_gram41_rightRows.map Grid.ofRows
private theorem box27928_13_gram41_right_eq : splitChild? row27928Orientation.signs box27928_13_gram41_run0 0 0 1 9 (105293067480561) true = box27928_13_gram41_right := by decide +kernel

private def box27928_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram41_left.bind (run row27928Orientation.signs 32 0x842084b742878274b482849182914291409194818721219084b7876471647192b4828472974276428732849164918291429132918091926182613261b251974194a0b490219071a473648193b983b083b3827382b182b082a162a06276428691649163914391829142913291a09180916091409192618261b25190312190))).map Grid.toRows)
private def box27928_13_gram42_run0 : Option (Grid 12) := box27928_13_gram42_run0Rows.map Grid.ofRows
private theorem box27928_13_gram42_run0_eq : (box27928_13_gram41_left.bind (run row27928Orientation.signs 32 0x842084b742878274b482849182914291409194818721219084b7876471647192b4828472974276428732849164918291429132918091926182613261b251974194a0b490219071a473648193b983b083b3827382b182b082a162a06276428691649163914391829142913291a09180916091409192618261b25190312190)) = box27928_13_gram42_run0 := by decide +kernel

private def box27928_13_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram42_run0.bind (run row27928Orientation.signs 31 0x842084b742878274b482849182914291409194818721219084b7876471647192b4828472974276428732849164918291429132918091926182613261b251))).map Grid.toRows)
private def box27928_13_gram42_run32 : Option (Grid 12) := box27928_13_gram42_run32Rows.map Grid.ofRows
private theorem box27928_13_gram42_run32_eq : (box27928_13_gram42_run0.bind (run row27928Orientation.signs 31 0x842084b742878274b482849182914291409194818721219084b7876471647192b4828472974276428732849164918291429132918091926182613261b251)) = box27928_13_gram42_run32 := by decide +kernel

private theorem box27928_13_gram42_run : box27928_13_gram41_left.bind (run row27928Orientation.signs 63 0x842084b742878274b482849182914291409194818721219084b7876471647192b4828472974276428732849164918291429132918091926182613261b251974194a0b490219071a473648193b983b083b3827382b182b082a162a06276428691649163914391829142913291a09180916091409192618261b25190312190) = box27928_13_gram42_run32 :=
  run_from_eq row27928Orientation.signs 32 31 0x842084b742878274b482849182914291409194818721219084b7876471647192b4828472974276428732849164918291429132918091926182613261b251974194a0b490219071a473648193b983b083b3827382b182b082a162a06276428691649163914391829142913291a09180916091409192618261b25190312190 box27928_13_gram42_run0_eq (box27928_13_gram42_run32_eq)

def box27928_13_gram42 : Tree 12 := .close 63 0x842084b742878274b482849182914291409194818721219084b7876471647192b4828472974276428732849164918291429132918091926182613261b251974194a0b490219071a473648193b983b083b3827382b182b082a162a06276428691649163914391829142913291a09180916091409192618261b25190312190
private theorem box27928_13_gram42_checked : box27928_13_gram42.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram41_left = true :=
  Tree.checkToFrom_close_eq box27928_13_gram42_run (by decide +kernel)

private def box27928_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram41_right.bind (run row27928Orientation.signs 32 0x8241219084b74287b4828472874287328491829142913291846192618261b451b251543194a0219073648193b182a06276428691649143918291429160914091946192615261b25190312190))).map Grid.toRows)
private def box27928_13_gram43_run0 : Option (Grid 12) := box27928_13_gram43_run0Rows.map Grid.ofRows
private theorem box27928_13_gram43_run0_eq : (box27928_13_gram41_right.bind (run row27928Orientation.signs 32 0x8241219084b74287b4828472874287328491829142913291846192618261b451b251543194a0219073648193b182a06276428691649143918291429160914091946192615261b25190312190)) = box27928_13_gram43_run0 := by decide +kernel

private def box27928_13_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram43_run0.bind (run row27928Orientation.signs 6 0x8241219084b74287b4828472))).map Grid.toRows)
private def box27928_13_gram43_run32 : Option (Grid 12) := box27928_13_gram43_run32Rows.map Grid.ofRows
private theorem box27928_13_gram43_run32_eq : (box27928_13_gram43_run0.bind (run row27928Orientation.signs 6 0x8241219084b74287b4828472)) = box27928_13_gram43_run32 := by decide +kernel

private theorem box27928_13_gram43_run : box27928_13_gram41_right.bind (run row27928Orientation.signs 38 0x8241219084b74287b4828472874287328491829142913291846192618261b451b251543194a0219073648193b182a06276428691649143918291429160914091946192615261b25190312190) = box27928_13_gram43_run32 :=
  run_from_eq row27928Orientation.signs 32 6 0x8241219084b74287b4828472874287328491829142913291846192618261b451b251543194a0219073648193b182a06276428691649143918291429160914091946192615261b25190312190 box27928_13_gram43_run0_eq (box27928_13_gram43_run32_eq)

def box27928_13_gram43 : Tree 12 := .close 38 0x8241219084b74287b4828472874287328491829142913291846192618261b451b251543194a0219073648193b182a06276428691649143918291429160914091946192615261b25190312190
private theorem box27928_13_gram43_checked : box27928_13_gram43.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box27928_13_gram43_run (by decide +kernel)

def box27928_13_gram41 : Tree 12 := .split 29 0xb18294a0a762a06273203210a29684934391829132914091926182615261b251603194a02190a196a06286916391a29160919461926152616031 1 9 (105293067480561) box27928_13_gram42 box27928_13_gram43
private theorem box27928_13_gram41_checked : box27928_13_gram41.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box27928_13_gram41_run box27928_13_gram41_left_eq box27928_13_gram41_right_eq box27928_13_gram42_checked box27928_13_gram43_checked

def box27928_13_gram37 : Tree 12 := .split 8 0xa091a0812190a196a096819380919031 1 6 (44999023496114) box27928_13_gram38 box27928_13_gram41
private theorem box27928_13_gram37_checked : box27928_13_gram37.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box27928_13_gram37_run box27928_13_gram37_left_eq box27928_13_gram37_right_eq box27928_13_gram38_checked box27928_13_gram41_checked

def box27928_13_gram29 : Tree 12 := .split 1 0x6031 1 9 (94777452432205) box27928_13_gram30 box27928_13_gram37
private theorem box27928_13_gram29_checked : box27928_13_gram29.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box27928_13_gram29_run box27928_13_gram29_left_eq box27928_13_gram29_right_eq box27928_13_gram30_checked box27928_13_gram37_checked

private def box27928_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram28_right.bind (run row27928Orientation.signs 2 0xa1966031))).map Grid.toRows)
private def box27928_13_gram44_run0 : Option (Grid 12) := box27928_13_gram44_run0Rows.map Grid.ofRows
private theorem box27928_13_gram44_run0_eq : (box27928_13_gram28_right.bind (run row27928Orientation.signs 2 0xa1966031)) = box27928_13_gram44_run0 := by decide +kernel

private theorem box27928_13_gram44_run : box27928_13_gram28_right.bind (run row27928Orientation.signs 2 0xa1966031) = box27928_13_gram44_run0 :=
  box27928_13_gram44_run0_eq

private def box27928_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram44_run0 0 0 1 9 (94777452432205) false).map Grid.toRows)
private def box27928_13_gram44_left : Option (Grid 12) := box27928_13_gram44_leftRows.map Grid.ofRows
private theorem box27928_13_gram44_left_eq : splitChild? row27928Orientation.signs box27928_13_gram44_run0 0 0 1 9 (94777452432205) false = box27928_13_gram44_left := by decide +kernel

private def box27928_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram44_run0 0 0 1 9 (94777452432205) true).map Grid.toRows)
private def box27928_13_gram44_right : Option (Grid 12) := box27928_13_gram44_rightRows.map Grid.ofRows
private theorem box27928_13_gram44_right_eq : splitChild? row27928Orientation.signs box27928_13_gram44_run0 0 0 1 9 (94777452432205) true = box27928_13_gram44_right := by decide +kernel

private def box27928_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram44_left.bind (run row27928Orientation.signs 16 0x8493439194a0a062a091a081a02160212190a296a196a2918091926190312190))).map Grid.toRows)
private def box27928_13_gram45_run0 : Option (Grid 12) := box27928_13_gram45_run0Rows.map Grid.ofRows
private theorem box27928_13_gram45_run0_eq : (box27928_13_gram44_left.bind (run row27928Orientation.signs 16 0x8493439194a0a062a091a081a02160212190a296a196a2918091926190312190)) = box27928_13_gram45_run0 := by decide +kernel

private theorem box27928_13_gram45_run : box27928_13_gram44_left.bind (run row27928Orientation.signs 16 0x8493439194a0a062a091a081a02160212190a296a196a2918091926190312190) = box27928_13_gram45_run0 :=
  box27928_13_gram45_run0_eq

private def box27928_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram45_run0 0 0 1 6 (79632486283686) false).map Grid.toRows)
private def box27928_13_gram45_left : Option (Grid 12) := box27928_13_gram45_leftRows.map Grid.ofRows
private theorem box27928_13_gram45_left_eq : splitChild? row27928Orientation.signs box27928_13_gram45_run0 0 0 1 6 (79632486283686) false = box27928_13_gram45_left := by decide +kernel

private def box27928_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram45_run0 0 0 1 6 (79632486283686) true).map Grid.toRows)
private def box27928_13_gram45_right : Option (Grid 12) := box27928_13_gram45_rightRows.map Grid.ofRows
private theorem box27928_13_gram45_right_eq : splitChild? row27928Orientation.signs box27928_13_gram45_run0 0 0 1 6 (79632486283686) true = box27928_13_gram45_right := by decide +kernel

private def box27928_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram45_left.bind (run row27928Orientation.signs 17 0x94a073a4a762a062a3914391a091409194a0a296a196a06260917361436192616031))).map Grid.toRows)
private def box27928_13_gram46_run0 : Option (Grid 12) := box27928_13_gram46_run0Rows.map Grid.ofRows
private theorem box27928_13_gram46_run0_eq : (box27928_13_gram45_left.bind (run row27928Orientation.signs 17 0x94a073a4a762a062a3914391a091409194a0a296a196a06260917361436192616031)) = box27928_13_gram46_run0 := by decide +kernel

private theorem box27928_13_gram46_run : box27928_13_gram45_left.bind (run row27928Orientation.signs 17 0x94a073a4a762a062a3914391a091409194a0a296a196a06260917361436192616031) = box27928_13_gram46_run0 :=
  box27928_13_gram46_run0_eq

private def box27928_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram46_run0 0 0 1 9 (84261837383849) false).map Grid.toRows)
private def box27928_13_gram46_left : Option (Grid 12) := box27928_13_gram46_leftRows.map Grid.ofRows
private theorem box27928_13_gram46_left_eq : splitChild? row27928Orientation.signs box27928_13_gram46_run0 0 0 1 9 (84261837383849) false = box27928_13_gram46_left := by decide +kernel

private def box27928_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram46_run0 0 0 1 9 (84261837383849) true).map Grid.toRows)
private def box27928_13_gram46_right : Option (Grid 12) := box27928_13_gram46_rightRows.map Grid.ofRows
private theorem box27928_13_gram46_right_eq : splitChild? row27928Orientation.signs box27928_13_gram46_run0 0 0 1 9 (84261837383849) true = box27928_13_gram46_right := by decide +kernel

private def box27928_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram46_left.bind (run row27928Orientation.signs 32 0x4287849142919481872194a0219084b7b486b685716471928472974287427642873286918491649182914291329140918561926132619741852194a021907140529673648193a0627642869164916391439182914291a091609140919561926190312190))).map Grid.toRows)
private def box27928_13_gram47_run0 : Option (Grid 12) := box27928_13_gram47_run0Rows.map Grid.ofRows
private theorem box27928_13_gram47_run0_eq : (box27928_13_gram46_left.bind (run row27928Orientation.signs 32 0x4287849142919481872194a0219084b7b486b685716471928472974287427642873286918491649182914291329140918561926132619741852194a021907140529673648193a0627642869164916391439182914291a091609140919561926190312190)) = box27928_13_gram47_run0 := by decide +kernel

private def box27928_13_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram47_run0.bind (run row27928Orientation.signs 18 0x4287849142919481872194a0219084b7b486b68571647192847297428742764287328691))).map Grid.toRows)
private def box27928_13_gram47_run32 : Option (Grid 12) := box27928_13_gram47_run32Rows.map Grid.ofRows
private theorem box27928_13_gram47_run32_eq : (box27928_13_gram47_run0.bind (run row27928Orientation.signs 18 0x4287849142919481872194a0219084b7b486b68571647192847297428742764287328691)) = box27928_13_gram47_run32 := by decide +kernel

private theorem box27928_13_gram47_run : box27928_13_gram46_left.bind (run row27928Orientation.signs 50 0x4287849142919481872194a0219084b7b486b685716471928472974287427642873286918491649182914291329140918561926132619741852194a021907140529673648193a0627642869164916391439182914291a091609140919561926190312190) = box27928_13_gram47_run32 :=
  run_from_eq row27928Orientation.signs 32 18 0x4287849142919481872194a0219084b7b486b685716471928472974287427642873286918491649182914291329140918561926132619741852194a021907140529673648193a0627642869164916391439182914291a091609140919561926190312190 box27928_13_gram47_run0_eq (box27928_13_gram47_run32_eq)

def box27928_13_gram47 : Tree 12 := .close 50 0x4287849142919481872194a0219084b7b486b685716471928472974287427642873286918491649182914291329140918561926132619741852194a021907140529673648193a0627642869164916391439182914291a091609140919561926190312190
private theorem box27928_13_gram47_checked : box27928_13_gram47.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram46_left = true :=
  Tree.checkToFrom_close_eq box27928_13_gram47_run (by decide +kernel)

private def box27928_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram46_right.bind (run row27928Orientation.signs 32 0x43203298428782748764847287427642873284916491829142913291409192613261862194a0219073648193a0627642649182914291609140919461926190312190))).map Grid.toRows)
private def box27928_13_gram48_run0 : Option (Grid 12) := box27928_13_gram48_run0Rows.map Grid.ofRows
private theorem box27928_13_gram48_run0_eq : (box27928_13_gram46_right.bind (run row27928Orientation.signs 32 0x43203298428782748764847287427642873284916491829142913291409192613261862194a0219073648193a0627642649182914291609140919461926190312190)) = box27928_13_gram48_run0 := by decide +kernel

private def box27928_13_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram48_run0.bind (run row27928Orientation.signs 1 0x4320))).map Grid.toRows)
private def box27928_13_gram48_run32 : Option (Grid 12) := box27928_13_gram48_run32Rows.map Grid.ofRows
private theorem box27928_13_gram48_run32_eq : (box27928_13_gram48_run0.bind (run row27928Orientation.signs 1 0x4320)) = box27928_13_gram48_run32 := by decide +kernel

private theorem box27928_13_gram48_run : box27928_13_gram46_right.bind (run row27928Orientation.signs 33 0x43203298428782748764847287427642873284916491829142913291409192613261862194a0219073648193a0627642649182914291609140919461926190312190) = box27928_13_gram48_run32 :=
  run_from_eq row27928Orientation.signs 32 1 0x43203298428782748764847287427642873284916491829142913291409192613261862194a0219073648193a0627642649182914291609140919461926190312190 box27928_13_gram48_run0_eq (box27928_13_gram48_run32_eq)

def box27928_13_gram48 : Tree 12 := .close 33 0x43203298428782748764847287427642873284916491829142913291409192613261862194a0219073648193a0627642649182914291609140919461926190312190
private theorem box27928_13_gram48_checked : box27928_13_gram48.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram46_right = true :=
  Tree.checkToFrom_close_eq box27928_13_gram48_run (by decide +kernel)

def box27928_13_gram46 : Tree 12 := .split 17 0x94a073a4a762a062a3914391a091409194a0a296a196a06260917361436192616031 1 9 (84261837383849) box27928_13_gram47 box27928_13_gram48
private theorem box27928_13_gram46_checked : box27928_13_gram46.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram45_left = true :=
  Tree.checkToFrom_split_eq box27928_13_gram46_run box27928_13_gram46_left_eq box27928_13_gram46_right_eq box27928_13_gram47_checked box27928_13_gram48_checked

private def box27928_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram45_right.bind (run row27928Orientation.signs 2 0x92102196))).map Grid.toRows)
private def box27928_13_gram49_run0 : Option (Grid 12) := box27928_13_gram49_run0Rows.map Grid.ofRows
private theorem box27928_13_gram49_run0_eq : (box27928_13_gram45_right.bind (run row27928Orientation.signs 2 0x92102196)) = box27928_13_gram49_run0 := by decide +kernel

private theorem box27928_13_gram49_run : box27928_13_gram45_right.bind (run row27928Orientation.signs 2 0x92102196) = box27928_13_gram49_run0 :=
  box27928_13_gram49_run0_eq

def box27928_13_gram49 : Tree 12 := .close 2 0x92102196
private theorem box27928_13_gram49_checked : box27928_13_gram49.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram45_right = true :=
  Tree.checkToFrom_close_eq box27928_13_gram49_run (by decide +kernel)

def box27928_13_gram45 : Tree 12 := .split 16 0x8493439194a0a062a091a081a02160212190a296a196a2918091926190312190 1 6 (79632486283686) box27928_13_gram46 box27928_13_gram49
private theorem box27928_13_gram45_checked : box27928_13_gram45.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram44_left = true :=
  Tree.checkToFrom_split_eq box27928_13_gram45_run box27928_13_gram45_left_eq box27928_13_gram45_right_eq box27928_13_gram46_checked box27928_13_gram49_checked

private def box27928_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram44_right.bind (run row27928Orientation.signs 4 0x9210219690312190))).map Grid.toRows)
private def box27928_13_gram50_run0 : Option (Grid 12) := box27928_13_gram50_run0Rows.map Grid.ofRows
private theorem box27928_13_gram50_run0_eq : (box27928_13_gram44_right.bind (run row27928Orientation.signs 4 0x9210219690312190)) = box27928_13_gram50_run0 := by decide +kernel

private theorem box27928_13_gram50_run : box27928_13_gram44_right.bind (run row27928Orientation.signs 4 0x9210219690312190) = box27928_13_gram50_run0 :=
  box27928_13_gram50_run0_eq

def box27928_13_gram50 : Tree 12 := .close 4 0x9210219690312190
private theorem box27928_13_gram50_checked : box27928_13_gram50.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box27928_13_gram50_run (by decide +kernel)

def box27928_13_gram44 : Tree 12 := .split 2 0xa1966031 1 9 (94777452432205) box27928_13_gram45 box27928_13_gram50
private theorem box27928_13_gram44_checked : box27928_13_gram44.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box27928_13_gram44_run box27928_13_gram44_left_eq box27928_13_gram44_right_eq box27928_13_gram45_checked box27928_13_gram50_checked

def box27928_13_gram28 : Tree 12 := .split 2 0x81939031 1 6 (62315754889900) box27928_13_gram29 box27928_13_gram44
theorem box27928_13_gram28_checked : box27928_13_gram28.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27928_13_gram28_run box27928_13_gram28_left_eq box27928_13_gram28_right_eq box27928_13_gram29_checked box27928_13_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
