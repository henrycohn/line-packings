module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box14.Bounds

/-! # Gram checks for row 27928 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27928_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram2_right.bind (run row27928Orientation.signs 2 0x81939031))).map Grid.toRows)
private def box27928_14_gram28_run0 : Option (Grid 12) := box27928_14_gram28_run0Rows.map Grid.ofRows
private theorem box27928_14_gram28_run0_eq : (box27928_14_gram2_right.bind (run row27928Orientation.signs 2 0x81939031)) = box27928_14_gram28_run0 := by decide +kernel

private theorem box27928_14_gram28_run : box27928_14_gram2_right.bind (run row27928Orientation.signs 2 0x81939031) = box27928_14_gram28_run0 :=
  box27928_14_gram28_run0_eq

private def box27928_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram28_run0 0 0 1 6 (63367385360038) false).map Grid.toRows)
private def box27928_14_gram28_left : Option (Grid 12) := box27928_14_gram28_leftRows.map Grid.ofRows
private theorem box27928_14_gram28_left_eq : splitChild? row27928Orientation.signs box27928_14_gram28_run0 0 0 1 6 (63367385360038) false = box27928_14_gram28_left := by decide +kernel

private def box27928_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram28_run0 0 0 1 6 (63367385360038) true).map Grid.toRows)
private def box27928_14_gram28_right : Option (Grid 12) := box27928_14_gram28_rightRows.map Grid.ofRows
private theorem box27928_14_gram28_right_eq : splitChild? row27928Orientation.signs box27928_14_gram28_run0 0 0 1 6 (63367385360038) true = box27928_14_gram28_right := by decide +kernel

private def box27928_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram28_left.bind (run row27928Orientation.signs 1 0x6031))).map Grid.toRows)
private def box27928_14_gram29_run0 : Option (Grid 12) := box27928_14_gram29_run0Rows.map Grid.ofRows
private theorem box27928_14_gram29_run0_eq : (box27928_14_gram28_left.bind (run row27928Orientation.signs 1 0x6031)) = box27928_14_gram29_run0 := by decide +kernel

private theorem box27928_14_gram29_run : box27928_14_gram28_left.bind (run row27928Orientation.signs 1 0x6031) = box27928_14_gram29_run0 :=
  box27928_14_gram29_run0_eq

private def box27928_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram29_run0 0 0 1 9 (95074690371571) false).map Grid.toRows)
private def box27928_14_gram29_left : Option (Grid 12) := box27928_14_gram29_leftRows.map Grid.ofRows
private theorem box27928_14_gram29_left_eq : splitChild? row27928Orientation.signs box27928_14_gram29_run0 0 0 1 9 (95074690371571) false = box27928_14_gram29_left := by decide +kernel

private def box27928_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram29_run0 0 0 1 9 (95074690371571) true).map Grid.toRows)
private def box27928_14_gram29_right : Option (Grid 12) := box27928_14_gram29_rightRows.map Grid.ofRows
private theorem box27928_14_gram29_right_eq : splitChild? row27928Orientation.signs box27928_14_gram29_run0 0 0 1 9 (95074690371571) true = box27928_14_gram29_right := by decide +kernel

private def box27928_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram29_left.bind (run row27928Orientation.signs 6 0x2190a1968193b08380919031))).map Grid.toRows)
private def box27928_14_gram30_run0 : Option (Grid 12) := box27928_14_gram30_run0Rows.map Grid.ofRows
private theorem box27928_14_gram30_run0_eq : (box27928_14_gram29_left.bind (run row27928Orientation.signs 6 0x2190a1968193b08380919031)) = box27928_14_gram30_run0 := by decide +kernel

private theorem box27928_14_gram30_run : box27928_14_gram29_left.bind (run row27928Orientation.signs 6 0x2190a1968193b08380919031) = box27928_14_gram30_run0 :=
  box27928_14_gram30_run0_eq

private def box27928_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram30_run0 0 0 1 6 (46072873809374) false).map Grid.toRows)
private def box27928_14_gram30_left : Option (Grid 12) := box27928_14_gram30_leftRows.map Grid.ofRows
private theorem box27928_14_gram30_left_eq : splitChild? row27928Orientation.signs box27928_14_gram30_run0 0 0 1 6 (46072873809374) false = box27928_14_gram30_left := by decide +kernel

private def box27928_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram30_run0 0 0 1 6 (46072873809374) true).map Grid.toRows)
private def box27928_14_gram30_right : Option (Grid 12) := box27928_14_gram30_rightRows.map Grid.ofRows
private theorem box27928_14_gram30_right_eq : splitChild? row27928Orientation.signs box27928_14_gram30_run0 0 0 1 6 (46072873809374) true = box27928_14_gram30_right := by decide +kernel

private def box27928_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram30_left.bind (run row27928Orientation.signs 32 0xb398b983b940b398b0a5b98394a0ba40b940b398b0a54091ba40b940b0a5ba90ba40b983b490b398b983b940b398b98394a0b940b398b9834091926194a02190b940b398b9864091b62194a0409194a0a586b0658493b65394a143a1a391a0918561536192615061a0316031a196ba8686916391))).map Grid.toRows)
private def box27928_14_gram31_run0 : Option (Grid 12) := box27928_14_gram31_run0Rows.map Grid.ofRows
private theorem box27928_14_gram31_run0_eq : (box27928_14_gram30_left.bind (run row27928Orientation.signs 32 0xb398b983b940b398b0a5b98394a0ba40b940b398b0a54091ba40b940b0a5ba90ba40b983b490b398b983b940b398b98394a0b940b398b9834091926194a02190b940b398b9864091b62194a0409194a0a586b0658493b65394a143a1a391a0918561536192615061a0316031a196ba8686916391)) = box27928_14_gram31_run0 := by decide +kernel

private def box27928_14_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram31_run0.bind (run row27928Orientation.signs 26 0xb398b983b940b398b0a5b98394a0ba40b940b398b0a54091ba40b940b0a5ba90ba40b983b490b398b983b940b398b98394a0b940))).map Grid.toRows)
private def box27928_14_gram31_run32 : Option (Grid 12) := box27928_14_gram31_run32Rows.map Grid.ofRows
private theorem box27928_14_gram31_run32_eq : (box27928_14_gram31_run0.bind (run row27928Orientation.signs 26 0xb398b983b940b398b0a5b98394a0ba40b940b398b0a54091ba40b940b0a5ba90ba40b983b490b398b983b940b398b98394a0b940)) = box27928_14_gram31_run32 := by decide +kernel

private theorem box27928_14_gram31_run : box27928_14_gram30_left.bind (run row27928Orientation.signs 58 0xb398b983b940b398b0a5b98394a0ba40b940b398b0a54091ba40b940b0a5ba90ba40b983b490b398b983b940b398b98394a0b940b398b9834091926194a02190b940b398b9864091b62194a0409194a0a586b0658493b65394a143a1a391a0918561536192615061a0316031a196ba8686916391) = box27928_14_gram31_run32 :=
  run_from_eq row27928Orientation.signs 32 26 0xb398b983b940b398b0a5b98394a0ba40b940b398b0a54091ba40b940b0a5ba90ba40b983b490b398b983b940b398b98394a0b940b398b9834091926194a02190b940b398b9864091b62194a0409194a0a586b0658493b65394a143a1a391a0918561536192615061a0316031a196ba8686916391 box27928_14_gram31_run0_eq (box27928_14_gram31_run32_eq)

private def box27928_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram31_run32 0 0 1 9 (84681828448088) false).map Grid.toRows)
private def box27928_14_gram31_left : Option (Grid 12) := box27928_14_gram31_leftRows.map Grid.ofRows
private theorem box27928_14_gram31_left_eq : splitChild? row27928Orientation.signs box27928_14_gram31_run32 0 0 1 9 (84681828448088) false = box27928_14_gram31_left := by decide +kernel

private def box27928_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram31_run32 0 0 1 9 (84681828448088) true).map Grid.toRows)
private def box27928_14_gram31_right : Option (Grid 12) := box27928_14_gram31_rightRows.map Grid.ofRows
private theorem box27928_14_gram31_right_eq : splitChild? row27928Orientation.signs box27928_14_gram31_run32 0 0 1 9 (84681828448088) true = box27928_14_gram31_right := by decide +kernel

private def box27928_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram31_left.bind (run row27928Orientation.signs 12 0x42b7b274429194a0b490b290b983b0838091409192619031))).map Grid.toRows)
private def box27928_14_gram32_run0 : Option (Grid 12) := box27928_14_gram32_run0Rows.map Grid.ofRows
private theorem box27928_14_gram32_run0_eq : (box27928_14_gram31_left.bind (run row27928Orientation.signs 12 0x42b7b274429194a0b490b290b983b0838091409192619031)) = box27928_14_gram32_run0 := by decide +kernel

private theorem box27928_14_gram32_run : box27928_14_gram31_left.bind (run row27928Orientation.signs 12 0x42b7b274429194a0b490b290b983b0838091409192619031) = box27928_14_gram32_run0 :=
  box27928_14_gram32_run0_eq

def box27928_14_gram32 : Tree 12 := .close 12 0x42b7b274429194a0b490b290b983b0838091409192619031
private theorem box27928_14_gram32_checked : box27928_14_gram32.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box27928_14_gram32_run (by decide +kernel)

private def box27928_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram31_right.bind (run row27928Orientation.signs 32 0x842084b74287827484728742873284913291826194a042902190321042b7b2747364b28373827362764286916491439142913291a09180919261826194a0b49021903210b398a196b0a58193b983b0838691a09180914091926190312190))).map Grid.toRows)
private def box27928_14_gram33_run0 : Option (Grid 12) := box27928_14_gram33_run0Rows.map Grid.ofRows
private theorem box27928_14_gram33_run0_eq : (box27928_14_gram31_right.bind (run row27928Orientation.signs 32 0x842084b74287827484728742873284913291826194a042902190321042b7b2747364b28373827362764286916491439142913291a09180919261826194a0b49021903210b398a196b0a58193b983b0838691a09180914091926190312190)) = box27928_14_gram33_run0 := by decide +kernel

private def box27928_14_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram33_run0.bind (run row27928Orientation.signs 15 0x842084b74287827484728742873284913291826194a042902190321042b7))).map Grid.toRows)
private def box27928_14_gram33_run32 : Option (Grid 12) := box27928_14_gram33_run32Rows.map Grid.ofRows
private theorem box27928_14_gram33_run32_eq : (box27928_14_gram33_run0.bind (run row27928Orientation.signs 15 0x842084b74287827484728742873284913291826194a042902190321042b7)) = box27928_14_gram33_run32 := by decide +kernel

private theorem box27928_14_gram33_run : box27928_14_gram31_right.bind (run row27928Orientation.signs 47 0x842084b74287827484728742873284913291826194a042902190321042b7b2747364b28373827362764286916491439142913291a09180919261826194a0b49021903210b398a196b0a58193b983b0838691a09180914091926190312190) = box27928_14_gram33_run32 :=
  run_from_eq row27928Orientation.signs 32 15 0x842084b74287827484728742873284913291826194a042902190321042b7b2747364b28373827362764286916491439142913291a09180919261826194a0b49021903210b398a196b0a58193b983b0838691a09180914091926190312190 box27928_14_gram33_run0_eq (box27928_14_gram33_run32_eq)

def box27928_14_gram33 : Tree 12 := .close 47 0x842084b74287827484728742873284913291826194a042902190321042b7b2747364b28373827362764286916491439142913291a09180919261826194a0b49021903210b398a196b0a58193b983b0838691a09180914091926190312190
private theorem box27928_14_gram33_checked : box27928_14_gram33.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box27928_14_gram33_run (by decide +kernel)

def box27928_14_gram31 : Tree 12 := .split 58 0xb398b983b940b398b0a5b98394a0ba40b940b398b0a54091ba40b940b0a5ba90ba40b983b490b398b983b940b398b98394a0b940b398b9834091926194a02190b940b398b9864091b62194a0409194a0a586b0658493b65394a143a1a391a0918561536192615061a0316031a196ba8686916391 1 9 (84681828448088) box27928_14_gram32 box27928_14_gram33
private theorem box27928_14_gram31_checked : box27928_14_gram31.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box27928_14_gram31_run box27928_14_gram31_left_eq box27928_14_gram31_right_eq box27928_14_gram32_checked box27928_14_gram33_checked

private def box27928_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram30_right.bind (run row27928Orientation.signs 22 0x409194a08493b182a06294a143a1a3918291926182615061b2512190a296a1968691a2916091926152616031))).map Grid.toRows)
private def box27928_14_gram34_run0 : Option (Grid 12) := box27928_14_gram34_run0Rows.map Grid.ofRows
private theorem box27928_14_gram34_run0_eq : (box27928_14_gram30_right.bind (run row27928Orientation.signs 22 0x409194a08493b182a06294a143a1a3918291926182615061b2512190a296a1968691a2916091926152616031)) = box27928_14_gram34_run0 := by decide +kernel

private theorem box27928_14_gram34_run : box27928_14_gram30_right.bind (run row27928Orientation.signs 22 0x409194a08493b182a06294a143a1a3918291926182615061b2512190a296a1968691a2916091926152616031) = box27928_14_gram34_run0 :=
  box27928_14_gram34_run0_eq

private def box27928_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram34_run0 0 0 1 9 (84681828448088) false).map Grid.toRows)
private def box27928_14_gram34_left : Option (Grid 12) := box27928_14_gram34_leftRows.map Grid.ofRows
private theorem box27928_14_gram34_left_eq : splitChild? row27928Orientation.signs box27928_14_gram34_run0 0 0 1 9 (84681828448088) false = box27928_14_gram34_left := by decide +kernel

private def box27928_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram34_run0 0 0 1 9 (84681828448088) true).map Grid.toRows)
private def box27928_14_gram34_right : Option (Grid 12) := box27928_14_gram34_rightRows.map Grid.ofRows
private theorem box27928_14_gram34_right_eq : splitChild? row27928Orientation.signs box27928_14_gram34_run0 0 0 1 9 (84681828448088) true = box27928_14_gram34_right := by decide +kernel

private def box27928_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram34_left.bind (run row27928Orientation.signs 32 0x942042b7b490b290b940b274b983b05194a0b398b198b983a0624291409194a0b490b940b398a296b0a5b983a0624091926194a02190b940a596a296ba86b386b0a5b685b6538691a09140919561856192615061ba21532194a021909510b398a596a296a196ba86b9868193b083b182a06286916391829132918091609140919561926182615261b251903194a021909510))).map Grid.toRows)
private def box27928_14_gram35_run0 : Option (Grid 12) := box27928_14_gram35_run0Rows.map Grid.ofRows
private theorem box27928_14_gram35_run0_eq : (box27928_14_gram34_left.bind (run row27928Orientation.signs 32 0x942042b7b490b290b940b274b983b05194a0b398b198b983a0624291409194a0b490b940b398a296b0a5b983a0624091926194a02190b940a596a296ba86b386b0a5b685b6538691a09140919561856192615061ba21532194a021909510b398a596a296a196ba86b9868193b083b182a06286916391829132918091609140919561926182615261b251903194a021909510)) = box27928_14_gram35_run0 := by decide +kernel

private def box27928_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram35_run0.bind (run row27928Orientation.signs 32 0x942042b7b490b290b940b274b983b05194a0b398b198b983a0624291409194a0b490b940b398a296b0a5b983a0624091926194a02190b940a596a296ba86b386b0a5b685b6538691a0914091956185619261))).map Grid.toRows)
private def box27928_14_gram35_run32 : Option (Grid 12) := box27928_14_gram35_run32Rows.map Grid.ofRows
private theorem box27928_14_gram35_run32_eq : (box27928_14_gram35_run0.bind (run row27928Orientation.signs 32 0x942042b7b490b290b940b274b983b05194a0b398b198b983a0624291409194a0b490b940b398a296b0a5b983a0624091926194a02190b940a596a296ba86b386b0a5b685b6538691a0914091956185619261)) = box27928_14_gram35_run32 := by decide +kernel

private def box27928_14_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram35_run32.bind (run row27928Orientation.signs 9 0x942042b7b490b290b940b274b983b05194a0))).map Grid.toRows)
private def box27928_14_gram35_run64 : Option (Grid 12) := box27928_14_gram35_run64Rows.map Grid.ofRows
private theorem box27928_14_gram35_run64_eq : (box27928_14_gram35_run32.bind (run row27928Orientation.signs 9 0x942042b7b490b290b940b274b983b05194a0)) = box27928_14_gram35_run64 := by decide +kernel

private theorem box27928_14_gram35_run : box27928_14_gram34_left.bind (run row27928Orientation.signs 73 0x942042b7b490b290b940b274b983b05194a0b398b198b983a0624291409194a0b490b940b398a296b0a5b983a0624091926194a02190b940a596a296ba86b386b0a5b685b6538691a09140919561856192615061ba21532194a021909510b398a596a296a196ba86b9868193b083b182a06286916391829132918091609140919561926182615261b251903194a021909510) = box27928_14_gram35_run64 :=
  run_from_eq row27928Orientation.signs 32 41 0x942042b7b490b290b940b274b983b05194a0b398b198b983a0624291409194a0b490b940b398a296b0a5b983a0624091926194a02190b940a596a296ba86b386b0a5b685b6538691a09140919561856192615061ba21532194a021909510b398a596a296a196ba86b9868193b083b182a06286916391829132918091609140919561926182615261b251903194a021909510 box27928_14_gram35_run0_eq (run_from_eq row27928Orientation.signs 32 9 0x942042b7b490b290b940b274b983b05194a0b398b198b983a0624291409194a0b490b940b398a296b0a5b983a0624091926194a02190b940a596a296ba86b386b0a5b685b6538691a0914091956185619261 box27928_14_gram35_run32_eq (box27928_14_gram35_run64_eq))

def box27928_14_gram35 : Tree 12 := .close 73 0x942042b7b490b290b940b274b983b05194a0b398b198b983a0624291409194a0b490b940b398a296b0a5b983a0624091926194a02190b940a596a296ba86b386b0a5b685b6538691a09140919561856192615061ba21532194a021909510b398a596a296a196ba86b9868193b083b182a06286916391829132918091609140919561926182615261b251903194a021909510
private theorem box27928_14_gram35_checked : box27928_14_gram35.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box27928_14_gram35_run (by decide +kernel)

private def box27928_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram34_right.bind (run row27928Orientation.signs 32 0x824121909240942084b7428784918291872194a0b49021907164b98371637642649142914091b381846192618261b05194a07364b1827362a0627642869164914391829142913291a091b25194a02190a296a1968193a0626391a091609140919261903194a0))).map Grid.toRows)
private def box27928_14_gram36_run0 : Option (Grid 12) := box27928_14_gram36_run0Rows.map Grid.ofRows
private theorem box27928_14_gram36_run0_eq : (box27928_14_gram34_right.bind (run row27928Orientation.signs 32 0x824121909240942084b7428784918291872194a0b49021907164b98371637642649142914091b381846192618261b05194a07364b1827362a0627642869164914391829142913291a091b25194a02190a296a1968193a0626391a091609140919261903194a0)) = box27928_14_gram36_run0 := by decide +kernel

private def box27928_14_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram36_run0.bind (run row27928Orientation.signs 19 0x824121909240942084b7428784918291872194a0b49021907164b98371637642649142914091))).map Grid.toRows)
private def box27928_14_gram36_run32 : Option (Grid 12) := box27928_14_gram36_run32Rows.map Grid.ofRows
private theorem box27928_14_gram36_run32_eq : (box27928_14_gram36_run0.bind (run row27928Orientation.signs 19 0x824121909240942084b7428784918291872194a0b49021907164b98371637642649142914091)) = box27928_14_gram36_run32 := by decide +kernel

private theorem box27928_14_gram36_run : box27928_14_gram34_right.bind (run row27928Orientation.signs 51 0x824121909240942084b7428784918291872194a0b49021907164b98371637642649142914091b381846192618261b05194a07364b1827362a0627642869164914391829142913291a091b25194a02190a296a1968193a0626391a091609140919261903194a0) = box27928_14_gram36_run32 :=
  run_from_eq row27928Orientation.signs 32 19 0x824121909240942084b7428784918291872194a0b49021907164b98371637642649142914091b381846192618261b05194a07364b1827362a0627642869164914391829142913291a091b25194a02190a296a1968193a0626391a091609140919261903194a0 box27928_14_gram36_run0_eq (box27928_14_gram36_run32_eq)

def box27928_14_gram36 : Tree 12 := .close 51 0x824121909240942084b7428784918291872194a0b49021907164b98371637642649142914091b381846192618261b05194a07364b1827362a0627642869164914391829142913291a091b25194a02190a296a1968193a0626391a091609140919261903194a0
private theorem box27928_14_gram36_checked : box27928_14_gram36.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box27928_14_gram36_run (by decide +kernel)

def box27928_14_gram34 : Tree 12 := .split 22 0x409194a08493b182a06294a143a1a3918291926182615061b2512190a296a1968691a2916091926152616031 1 9 (84681828448088) box27928_14_gram35 box27928_14_gram36
private theorem box27928_14_gram34_checked : box27928_14_gram34.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box27928_14_gram34_run box27928_14_gram34_left_eq box27928_14_gram34_right_eq box27928_14_gram35_checked box27928_14_gram36_checked

def box27928_14_gram30 : Tree 12 := .split 6 0x2190a1968193b08380919031 1 6 (46072873809374) box27928_14_gram31 box27928_14_gram34
private theorem box27928_14_gram30_checked : box27928_14_gram30.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram29_left = true :=
  Tree.checkToFrom_split_eq box27928_14_gram30_run box27928_14_gram30_left_eq box27928_14_gram30_right_eq box27928_14_gram31_checked box27928_14_gram34_checked

private def box27928_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram29_right.bind (run row27928Orientation.signs 8 0xa091a0812190a196a096819380919031))).map Grid.toRows)
private def box27928_14_gram37_run0 : Option (Grid 12) := box27928_14_gram37_run0Rows.map Grid.ofRows
private theorem box27928_14_gram37_run0_eq : (box27928_14_gram29_right.bind (run row27928Orientation.signs 8 0xa091a0812190a196a096819380919031)) = box27928_14_gram37_run0 := by decide +kernel

private theorem box27928_14_gram37_run : box27928_14_gram29_right.bind (run row27928Orientation.signs 8 0xa091a0812190a196a096819380919031) = box27928_14_gram37_run0 :=
  box27928_14_gram37_run0_eq

private def box27928_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram37_run0 0 0 1 6 (46072873809374) false).map Grid.toRows)
private def box27928_14_gram37_left : Option (Grid 12) := box27928_14_gram37_leftRows.map Grid.ofRows
private theorem box27928_14_gram37_left_eq : splitChild? row27928Orientation.signs box27928_14_gram37_run0 0 0 1 6 (46072873809374) false = box27928_14_gram37_left := by decide +kernel

private def box27928_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram37_run0 0 0 1 6 (46072873809374) true).map Grid.toRows)
private def box27928_14_gram37_right : Option (Grid 12) := box27928_14_gram37_rightRows.map Grid.ofRows
private theorem box27928_14_gram37_right_eq : splitChild? row27928Orientation.signs box27928_14_gram37_run0 0 0 1 6 (46072873809374) true = box27928_14_gram37_right := by decide +kernel

private def box27928_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram37_left.bind (run row27928Orientation.signs 16 0x94a0a2968493a06243914091603194a0a0626391a29160915461926150616031))).map Grid.toRows)
private def box27928_14_gram38_run0 : Option (Grid 12) := box27928_14_gram38_run0Rows.map Grid.ofRows
private theorem box27928_14_gram38_run0_eq : (box27928_14_gram37_left.bind (run row27928Orientation.signs 16 0x94a0a2968493a06243914091603194a0a0626391a29160915461926150616031)) = box27928_14_gram38_run0 := by decide +kernel

private theorem box27928_14_gram38_run : box27928_14_gram37_left.bind (run row27928Orientation.signs 16 0x94a0a2968493a06243914091603194a0a0626391a29160915461926150616031) = box27928_14_gram38_run0 :=
  box27928_14_gram38_run0_eq

private def box27928_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram38_run0 0 0 1 9 (105467552295054) false).map Grid.toRows)
private def box27928_14_gram38_left : Option (Grid 12) := box27928_14_gram38_leftRows.map Grid.ofRows
private theorem box27928_14_gram38_left_eq : splitChild? row27928Orientation.signs box27928_14_gram38_run0 0 0 1 9 (105467552295054) false = box27928_14_gram38_left := by decide +kernel

private def box27928_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram38_run0 0 0 1 9 (105467552295054) true).map Grid.toRows)
private def box27928_14_gram38_right : Option (Grid 12) := box27928_14_gram38_rightRows.map Grid.ofRows
private theorem box27928_14_gram38_right_eq : splitChild? row27928Orientation.signs box27928_14_gram38_run0 0 0 1 9 (105467552295054) true = box27928_14_gram38_right := by decide +kernel

private def box27928_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram38_left.bind (run row27928Orientation.signs 32 0x94204287849140919481872184b7716487428732763242913291948194a02190321084b773648754715473828472a0628732763275328491649143914291329140918561926182615431602194a0b490429021903210a296b0657364b983b653b38273827362a062764286916491439142913291a0915361926182615061b251602194a021903210a296a1968193b083a062869163918091609140919261526190312190))).map Grid.toRows)
private def box27928_14_gram39_run0 : Option (Grid 12) := box27928_14_gram39_run0Rows.map Grid.ofRows
private theorem box27928_14_gram39_run0_eq : (box27928_14_gram38_left.bind (run row27928Orientation.signs 32 0x94204287849140919481872184b7716487428732763242913291948194a02190321084b773648754715473828472a0628732763275328491649143914291329140918561926182615431602194a0b490429021903210a296b0657364b983b653b38273827362a062764286916491439142913291a0915361926182615061b251602194a021903210a296a1968193b083a062869163918091609140919261526190312190)) = box27928_14_gram39_run0 := by decide +kernel

private def box27928_14_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram39_run0.bind (run row27928Orientation.signs 32 0x94204287849140919481872184b7716487428732763242913291948194a02190321084b773648754715473828472a0628732763275328491649143914291329140918561926182615431602194a0b490429021903210a296b0657364b983b653b3827382))).map Grid.toRows)
private def box27928_14_gram39_run32 : Option (Grid 12) := box27928_14_gram39_run32Rows.map Grid.ofRows
private theorem box27928_14_gram39_run32_eq : (box27928_14_gram39_run0.bind (run row27928Orientation.signs 32 0x94204287849140919481872184b7716487428732763242913291948194a02190321084b773648754715473828472a0628732763275328491649143914291329140918561926182615431602194a0b490429021903210a296b0657364b983b653b3827382)) = box27928_14_gram39_run32 := by decide +kernel

private def box27928_14_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram39_run32.bind (run row27928Orientation.signs 18 0x94204287849140919481872184b7716487428732763242913291948194a02190321084b7))).map Grid.toRows)
private def box27928_14_gram39_run64 : Option (Grid 12) := box27928_14_gram39_run64Rows.map Grid.ofRows
private theorem box27928_14_gram39_run64_eq : (box27928_14_gram39_run32.bind (run row27928Orientation.signs 18 0x94204287849140919481872184b7716487428732763242913291948194a02190321084b7)) = box27928_14_gram39_run64 := by decide +kernel

private theorem box27928_14_gram39_run : box27928_14_gram38_left.bind (run row27928Orientation.signs 82 0x94204287849140919481872184b7716487428732763242913291948194a02190321084b773648754715473828472a0628732763275328491649143914291329140918561926182615431602194a0b490429021903210a296b0657364b983b653b38273827362a062764286916491439142913291a0915361926182615061b251602194a021903210a296a1968193b083a062869163918091609140919261526190312190) = box27928_14_gram39_run64 :=
  run_from_eq row27928Orientation.signs 32 50 0x94204287849140919481872184b7716487428732763242913291948194a02190321084b773648754715473828472a0628732763275328491649143914291329140918561926182615431602194a0b490429021903210a296b0657364b983b653b38273827362a062764286916491439142913291a0915361926182615061b251602194a021903210a296a1968193b083a062869163918091609140919261526190312190 box27928_14_gram39_run0_eq (run_from_eq row27928Orientation.signs 32 18 0x94204287849140919481872184b7716487428732763242913291948194a02190321084b773648754715473828472a0628732763275328491649143914291329140918561926182615431602194a0b490429021903210a296b0657364b983b653b3827382 box27928_14_gram39_run32_eq (box27928_14_gram39_run64_eq))

def box27928_14_gram39 : Tree 12 := .close 82 0x94204287849140919481872184b7716487428732763242913291948194a02190321084b773648754715473828472a0628732763275328491649143914291329140918561926182615431602194a0b490429021903210a296b0657364b983b653b38273827362a062764286916491439142913291a0915361926182615061b251602194a021903210a296a1968193b083a062869163918091609140919261526190312190
private theorem box27928_14_gram39_checked : box27928_14_gram39.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram38_left = true :=
  Tree.checkToFrom_close_eq box27928_14_gram39_run (by decide +kernel)

private def box27928_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram38_right.bind (run row27928Orientation.signs 32 0x9420428787428491829142914091948194a0219084b74287a06284918291429192618261b451405154318721602194a0219060a9a296a09571647154b1827532649143918291826140519541543194a0a0957364a0627642869164914391429132914091536192615061b25195415431602194a02190732095103210a296a0958193a062639132916091409195619261526190312190))).map Grid.toRows)
private def box27928_14_gram40_run0 : Option (Grid 12) := box27928_14_gram40_run0Rows.map Grid.ofRows
private theorem box27928_14_gram40_run0_eq : (box27928_14_gram38_right.bind (run row27928Orientation.signs 32 0x9420428787428491829142914091948194a0219084b74287a06284918291429192618261b451405154318721602194a0219060a9a296a09571647154b1827532649143918291826140519541543194a0a0957364a0627642869164914391429132914091536192615061b25195415431602194a02190732095103210a296a0958193a062639132916091409195619261526190312190)) = box27928_14_gram40_run0 := by decide +kernel

private def box27928_14_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram40_run0.bind (run row27928Orientation.signs 32 0x9420428787428491829142914091948194a0219084b74287a06284918291429192618261b451405154318721602194a0219060a9a296a09571647154b1827532649143918291826140519541543194a0a0957364a062))).map Grid.toRows)
private def box27928_14_gram40_run32 : Option (Grid 12) := box27928_14_gram40_run32Rows.map Grid.ofRows
private theorem box27928_14_gram40_run32_eq : (box27928_14_gram40_run0.bind (run row27928Orientation.signs 32 0x9420428787428491829142914091948194a0219084b74287a06284918291429192618261b451405154318721602194a0219060a9a296a09571647154b1827532649143918291826140519541543194a0a0957364a062)) = box27928_14_gram40_run32 := by decide +kernel

private def box27928_14_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram40_run32.bind (run row27928Orientation.signs 11 0x9420428787428491829142914091948194a0219084b7))).map Grid.toRows)
private def box27928_14_gram40_run64 : Option (Grid 12) := box27928_14_gram40_run64Rows.map Grid.ofRows
private theorem box27928_14_gram40_run64_eq : (box27928_14_gram40_run32.bind (run row27928Orientation.signs 11 0x9420428787428491829142914091948194a0219084b7)) = box27928_14_gram40_run64 := by decide +kernel

private theorem box27928_14_gram40_run : box27928_14_gram38_right.bind (run row27928Orientation.signs 75 0x9420428787428491829142914091948194a0219084b74287a06284918291429192618261b451405154318721602194a0219060a9a296a09571647154b1827532649143918291826140519541543194a0a0957364a0627642869164914391429132914091536192615061b25195415431602194a02190732095103210a296a0958193a062639132916091409195619261526190312190) = box27928_14_gram40_run64 :=
  run_from_eq row27928Orientation.signs 32 43 0x9420428787428491829142914091948194a0219084b74287a06284918291429192618261b451405154318721602194a0219060a9a296a09571647154b1827532649143918291826140519541543194a0a0957364a0627642869164914391429132914091536192615061b25195415431602194a02190732095103210a296a0958193a062639132916091409195619261526190312190 box27928_14_gram40_run0_eq (run_from_eq row27928Orientation.signs 32 11 0x9420428787428491829142914091948194a0219084b74287a06284918291429192618261b451405154318721602194a0219060a9a296a09571647154b1827532649143918291826140519541543194a0a0957364a062 box27928_14_gram40_run32_eq (box27928_14_gram40_run64_eq))

def box27928_14_gram40 : Tree 12 := .close 75 0x9420428787428491829142914091948194a0219084b74287a06284918291429192618261b451405154318721602194a0219060a9a296a09571647154b1827532649143918291826140519541543194a0a0957364a0627642869164914391429132914091536192615061b25195415431602194a02190732095103210a296a0958193a062639132916091409195619261526190312190
private theorem box27928_14_gram40_checked : box27928_14_gram40.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box27928_14_gram40_run (by decide +kernel)

def box27928_14_gram38 : Tree 12 := .split 16 0x94a0a2968493a06243914091603194a0a0626391a29160915461926150616031 1 9 (105467552295054) box27928_14_gram39 box27928_14_gram40
private theorem box27928_14_gram38_checked : box27928_14_gram38.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram37_left = true :=
  Tree.checkToFrom_split_eq box27928_14_gram38_run box27928_14_gram38_left_eq box27928_14_gram38_right_eq box27928_14_gram39_checked box27928_14_gram40_checked

private def box27928_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram37_right.bind (run row27928Orientation.signs 32 0xb182b251543194a0b182a762a0624091926182615261b25194a0219073203210a29684936092a0624391829132914091926194a02190a296a0628691a29194617361926152616031))).map Grid.toRows)
private def box27928_14_gram41_run0 : Option (Grid 12) := box27928_14_gram41_run0Rows.map Grid.ofRows
private theorem box27928_14_gram41_run0_eq : (box27928_14_gram37_right.bind (run row27928Orientation.signs 32 0xb182b251543194a0b182a762a0624091926182615261b25194a0219073203210a29684936092a0624391829132914091926194a02190a296a0628691a29194617361926152616031)) = box27928_14_gram41_run0 := by decide +kernel

private def box27928_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram41_run0.bind (run row27928Orientation.signs 4 0xb182b251543194a0))).map Grid.toRows)
private def box27928_14_gram41_run32 : Option (Grid 12) := box27928_14_gram41_run32Rows.map Grid.ofRows
private theorem box27928_14_gram41_run32_eq : (box27928_14_gram41_run0.bind (run row27928Orientation.signs 4 0xb182b251543194a0)) = box27928_14_gram41_run32 := by decide +kernel

private theorem box27928_14_gram41_run : box27928_14_gram37_right.bind (run row27928Orientation.signs 36 0xb182b251543194a0b182a762a0624091926182615261b25194a0219073203210a29684936092a0624391829132914091926194a02190a296a0628691a29194617361926152616031) = box27928_14_gram41_run32 :=
  run_from_eq row27928Orientation.signs 32 4 0xb182b251543194a0b182a762a0624091926182615261b25194a0219073203210a29684936092a0624391829132914091926194a02190a296a0628691a29194617361926152616031 box27928_14_gram41_run0_eq (box27928_14_gram41_run32_eq)

private def box27928_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram41_run32 0 0 1 9 (105467552295054) false).map Grid.toRows)
private def box27928_14_gram41_left : Option (Grid 12) := box27928_14_gram41_leftRows.map Grid.ofRows
private theorem box27928_14_gram41_left_eq : splitChild? row27928Orientation.signs box27928_14_gram41_run32 0 0 1 9 (105467552295054) false = box27928_14_gram41_left := by decide +kernel

private def box27928_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram41_run32 0 0 1 9 (105467552295054) true).map Grid.toRows)
private def box27928_14_gram41_right : Option (Grid 12) := box27928_14_gram41_rightRows.map Grid.ofRows
private theorem box27928_14_gram41_right_eq : splitChild? row27928Orientation.signs box27928_14_gram41_run32 0 0 1 9 (105467552295054) true = box27928_14_gram41_right := by decide +kernel

private def box27928_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram41_left.bind (run row27928Orientation.signs 32 0x80748764706470924092974276428491409197819481976194216421219084b742877164b48271828472874276428732849164918291429132918461926182613261b25194a0b490219071a473648193b983b083b382b182b082a162a06276428691649163914391829142913291809160914091926182615261b25190312190))).map Grid.toRows)
private def box27928_14_gram42_run0 : Option (Grid 12) := box27928_14_gram42_run0Rows.map Grid.ofRows
private theorem box27928_14_gram42_run0_eq : (box27928_14_gram41_left.bind (run row27928Orientation.signs 32 0x80748764706470924092974276428491409197819481976194216421219084b742877164b48271828472874276428732849164918291429132918461926182613261b25194a0b490219071a473648193b983b083b382b182b082a162a06276428691649163914391829142913291809160914091926182615261b25190312190)) = box27928_14_gram42_run0 := by decide +kernel

private def box27928_14_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram42_run0.bind (run row27928Orientation.signs 32 0x80748764706470924092974276428491409197819481976194216421219084b742877164b4827182847287427642873284916491829142913291846192618261))).map Grid.toRows)
private def box27928_14_gram42_run32 : Option (Grid 12) := box27928_14_gram42_run32Rows.map Grid.ofRows
private theorem box27928_14_gram42_run32_eq : (box27928_14_gram42_run0.bind (run row27928Orientation.signs 32 0x80748764706470924092974276428491409197819481976194216421219084b742877164b4827182847287427642873284916491829142913291846192618261)) = box27928_14_gram42_run32 := by decide +kernel

private theorem box27928_14_gram42_run : box27928_14_gram41_left.bind (run row27928Orientation.signs 64 0x80748764706470924092974276428491409197819481976194216421219084b742877164b48271828472874276428732849164918291429132918461926182613261b25194a0b490219071a473648193b983b083b382b182b082a162a06276428691649163914391829142913291809160914091926182615261b25190312190) = box27928_14_gram42_run32 :=
  run_from_eq row27928Orientation.signs 32 32 0x80748764706470924092974276428491409197819481976194216421219084b742877164b48271828472874276428732849164918291429132918461926182613261b25194a0b490219071a473648193b983b083b382b182b082a162a06276428691649163914391829142913291809160914091926182615261b25190312190 box27928_14_gram42_run0_eq (box27928_14_gram42_run32_eq)

def box27928_14_gram42 : Tree 12 := .close 64 0x80748764706470924092974276428491409197819481976194216421219084b742877164b48271828472874276428732849164918291429132918461926182613261b25194a0b490219071a473648193b983b083b382b182b082a162a06276428691649163914391829142913291809160914091926182615261b25190312190
private theorem box27928_14_gram42_checked : box27928_14_gram42.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram41_left = true :=
  Tree.checkToFrom_close_eq box27928_14_gram42_run (by decide +kernel)

private def box27928_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram41_right.bind (run row27928Orientation.signs 32 0x80748764706480437092409284726042849143918291429140919781948197619421219084b742877164b48271828472874276428732849164918291429192618261b451b2515431862194a02190529673648193b182a06276428691649143918291429180916091409194619261954190312190))).map Grid.toRows)
private def box27928_14_gram43_run0 : Option (Grid 12) := box27928_14_gram43_run0Rows.map Grid.ofRows
private theorem box27928_14_gram43_run0_eq : (box27928_14_gram41_right.bind (run row27928Orientation.signs 32 0x80748764706480437092409284726042849143918291429140919781948197619421219084b742877164b48271828472874276428732849164918291429192618261b451b2515431862194a02190529673648193b182a06276428691649143918291429180916091409194619261954190312190)) = box27928_14_gram43_run0 := by decide +kernel

private def box27928_14_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram43_run0.bind (run row27928Orientation.signs 26 0x80748764706480437092409284726042849143918291429140919781948197619421219084b742877164b4827182847287427642))).map Grid.toRows)
private def box27928_14_gram43_run32 : Option (Grid 12) := box27928_14_gram43_run32Rows.map Grid.ofRows
private theorem box27928_14_gram43_run32_eq : (box27928_14_gram43_run0.bind (run row27928Orientation.signs 26 0x80748764706480437092409284726042849143918291429140919781948197619421219084b742877164b4827182847287427642)) = box27928_14_gram43_run32 := by decide +kernel

private theorem box27928_14_gram43_run : box27928_14_gram41_right.bind (run row27928Orientation.signs 58 0x80748764706480437092409284726042849143918291429140919781948197619421219084b742877164b48271828472874276428732849164918291429192618261b451b2515431862194a02190529673648193b182a06276428691649143918291429180916091409194619261954190312190) = box27928_14_gram43_run32 :=
  run_from_eq row27928Orientation.signs 32 26 0x80748764706480437092409284726042849143918291429140919781948197619421219084b742877164b48271828472874276428732849164918291429192618261b451b2515431862194a02190529673648193b182a06276428691649143918291429180916091409194619261954190312190 box27928_14_gram43_run0_eq (box27928_14_gram43_run32_eq)

def box27928_14_gram43 : Tree 12 := .close 58 0x80748764706480437092409284726042849143918291429140919781948197619421219084b742877164b48271828472874276428732849164918291429192618261b451b2515431862194a02190529673648193b182a06276428691649143918291429180916091409194619261954190312190
private theorem box27928_14_gram43_checked : box27928_14_gram43.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram41_right = true :=
  Tree.checkToFrom_close_eq box27928_14_gram43_run (by decide +kernel)

def box27928_14_gram41 : Tree 12 := .split 36 0xb182b251543194a0b182a762a0624091926182615261b25194a0219073203210a29684936092a0624391829132914091926194a02190a296a0628691a29194617361926152616031 1 9 (105467552295054) box27928_14_gram42 box27928_14_gram43
private theorem box27928_14_gram41_checked : box27928_14_gram41.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box27928_14_gram41_run box27928_14_gram41_left_eq box27928_14_gram41_right_eq box27928_14_gram42_checked box27928_14_gram43_checked

def box27928_14_gram37 : Tree 12 := .split 8 0xa091a0812190a196a096819380919031 1 6 (46072873809374) box27928_14_gram38 box27928_14_gram41
private theorem box27928_14_gram37_checked : box27928_14_gram37.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram29_right = true :=
  Tree.checkToFrom_split_eq box27928_14_gram37_run box27928_14_gram37_left_eq box27928_14_gram37_right_eq box27928_14_gram38_checked box27928_14_gram41_checked

def box27928_14_gram29 : Tree 12 := .split 1 0x6031 1 9 (95074690371571) box27928_14_gram30 box27928_14_gram37
private theorem box27928_14_gram29_checked : box27928_14_gram29.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box27928_14_gram29_run box27928_14_gram29_left_eq box27928_14_gram29_right_eq box27928_14_gram30_checked box27928_14_gram37_checked

private def box27928_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram28_right.bind (run row27928Orientation.signs 1 0xa196))).map Grid.toRows)
private def box27928_14_gram44_run0 : Option (Grid 12) := box27928_14_gram44_run0Rows.map Grid.ofRows
private theorem box27928_14_gram44_run0_eq : (box27928_14_gram28_right.bind (run row27928Orientation.signs 1 0xa196)) = box27928_14_gram44_run0 := by decide +kernel

private theorem box27928_14_gram44_run : box27928_14_gram28_right.bind (run row27928Orientation.signs 1 0xa196) = box27928_14_gram44_run0 :=
  box27928_14_gram44_run0_eq

private def box27928_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram44_run0 0 0 1 9 (95074690371571) false).map Grid.toRows)
private def box27928_14_gram44_left : Option (Grid 12) := box27928_14_gram44_leftRows.map Grid.ofRows
private theorem box27928_14_gram44_left_eq : splitChild? row27928Orientation.signs box27928_14_gram44_run0 0 0 1 9 (95074690371571) false = box27928_14_gram44_left := by decide +kernel

private def box27928_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram44_run0 0 0 1 9 (95074690371571) true).map Grid.toRows)
private def box27928_14_gram44_right : Option (Grid 12) := box27928_14_gram44_rightRows.map Grid.ofRows
private theorem box27928_14_gram44_right_eq : splitChild? row27928Orientation.signs box27928_14_gram44_run0 0 0 1 9 (95074690371571) true = box27928_14_gram44_right := by decide +kernel

private def box27928_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram44_left.bind (run row27928Orientation.signs 18 0x8493439194a0a0626092a091a0819261a02160212190a296a196a2918091926190312190))).map Grid.toRows)
private def box27928_14_gram45_run0 : Option (Grid 12) := box27928_14_gram45_run0Rows.map Grid.ofRows
private theorem box27928_14_gram45_run0_eq : (box27928_14_gram44_left.bind (run row27928Orientation.signs 18 0x8493439194a0a0626092a091a0819261a02160212190a296a196a2918091926190312190)) = box27928_14_gram45_run0 := by decide +kernel

private theorem box27928_14_gram45_run : box27928_14_gram44_left.bind (run row27928Orientation.signs 18 0x8493439194a0a0626092a091a0819261a02160212190a296a196a2918091926190312190) = box27928_14_gram45_run0 :=
  box27928_14_gram45_run0_eq

private def box27928_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram45_run0 0 0 1 6 (80661896910702) false).map Grid.toRows)
private def box27928_14_gram45_left : Option (Grid 12) := box27928_14_gram45_leftRows.map Grid.ofRows
private theorem box27928_14_gram45_left_eq : splitChild? row27928Orientation.signs box27928_14_gram45_run0 0 0 1 6 (80661896910702) false = box27928_14_gram45_left := by decide +kernel

private def box27928_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram45_run0 0 0 1 6 (80661896910702) true).map Grid.toRows)
private def box27928_14_gram45_right : Option (Grid 12) := box27928_14_gram45_rightRows.map Grid.ofRows
private theorem box27928_14_gram45_right_eq : splitChild? row27928Orientation.signs box27928_14_gram45_run0 0 0 1 6 (80661896910702) true = box27928_14_gram45_right := by decide +kernel

private def box27928_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram45_left.bind (run row27928Orientation.signs 17 0x94a0a062409194a0a29673a46092a762a062a391409192612190a296a19692616031))).map Grid.toRows)
private def box27928_14_gram46_run0 : Option (Grid 12) := box27928_14_gram46_run0Rows.map Grid.ofRows
private theorem box27928_14_gram46_run0_eq : (box27928_14_gram45_left.bind (run row27928Orientation.signs 17 0x94a0a062409194a0a29673a46092a762a062a391409192612190a296a19692616031)) = box27928_14_gram46_run0 := by decide +kernel

private theorem box27928_14_gram46_run : box27928_14_gram45_left.bind (run row27928Orientation.signs 17 0x94a0a062409194a0a29673a46092a762a062a391409192612190a296a19692616031) = box27928_14_gram46_run0 :=
  box27928_14_gram46_run0_eq

private def box27928_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram46_run0 0 0 1 9 (84681828448088) false).map Grid.toRows)
private def box27928_14_gram46_left : Option (Grid 12) := box27928_14_gram46_leftRows.map Grid.ofRows
private theorem box27928_14_gram46_left_eq : splitChild? row27928Orientation.signs box27928_14_gram46_run0 0 0 1 9 (84681828448088) false = box27928_14_gram46_left := by decide +kernel

private def box27928_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram46_run0 0 0 1 9 (84681828448088) true).map Grid.toRows)
private def box27928_14_gram46_right : Option (Grid 12) := box27928_14_gram46_rightRows.map Grid.ofRows
private theorem box27928_14_gram46_right_eq : splitChild? row27928Orientation.signs box27928_14_gram46_run0 0 0 1 9 (84681828448088) true = box27928_14_gram46_right := by decide +kernel

private def box27928_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram46_left.bind (run row27928Orientation.signs 29 0x9420428784914091872194a0716471929742764264918291429140919261974194a02190714081937082a0628291a09160914091926190312190))).map Grid.toRows)
private def box27928_14_gram47_run0 : Option (Grid 12) := box27928_14_gram47_run0Rows.map Grid.ofRows
private theorem box27928_14_gram47_run0_eq : (box27928_14_gram46_left.bind (run row27928Orientation.signs 29 0x9420428784914091872194a0716471929742764264918291429140919261974194a02190714081937082a0628291a09160914091926190312190)) = box27928_14_gram47_run0 := by decide +kernel

private theorem box27928_14_gram47_run : box27928_14_gram46_left.bind (run row27928Orientation.signs 29 0x9420428784914091872194a0716471929742764264918291429140919261974194a02190714081937082a0628291a09160914091926190312190) = box27928_14_gram47_run0 :=
  box27928_14_gram47_run0_eq

def box27928_14_gram47 : Tree 12 := .close 29 0x9420428784914091872194a0716471929742764264918291429140919261974194a02190714081937082a0628291a09160914091926190312190
private theorem box27928_14_gram47_checked : box27928_14_gram47.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram46_left = true :=
  Tree.checkToFrom_close_eq box27928_14_gram47_run (by decide +kernel)

private def box27928_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram46_right.bind (run row27928Orientation.signs 32 0x642042878764609284728742764287328491649182914291329140919261862194a02190219673648193a06276426491439182914291609140919461926190312190))).map Grid.toRows)
private def box27928_14_gram48_run0 : Option (Grid 12) := box27928_14_gram48_run0Rows.map Grid.ofRows
private theorem box27928_14_gram48_run0_eq : (box27928_14_gram46_right.bind (run row27928Orientation.signs 32 0x642042878764609284728742764287328491649182914291329140919261862194a02190219673648193a06276426491439182914291609140919461926190312190)) = box27928_14_gram48_run0 := by decide +kernel

private def box27928_14_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram48_run0.bind (run row27928Orientation.signs 1 0x6420))).map Grid.toRows)
private def box27928_14_gram48_run32 : Option (Grid 12) := box27928_14_gram48_run32Rows.map Grid.ofRows
private theorem box27928_14_gram48_run32_eq : (box27928_14_gram48_run0.bind (run row27928Orientation.signs 1 0x6420)) = box27928_14_gram48_run32 := by decide +kernel

private theorem box27928_14_gram48_run : box27928_14_gram46_right.bind (run row27928Orientation.signs 33 0x642042878764609284728742764287328491649182914291329140919261862194a02190219673648193a06276426491439182914291609140919461926190312190) = box27928_14_gram48_run32 :=
  run_from_eq row27928Orientation.signs 32 1 0x642042878764609284728742764287328491649182914291329140919261862194a02190219673648193a06276426491439182914291609140919461926190312190 box27928_14_gram48_run0_eq (box27928_14_gram48_run32_eq)

def box27928_14_gram48 : Tree 12 := .close 33 0x642042878764609284728742764287328491649182914291329140919261862194a02190219673648193a06276426491439182914291609140919461926190312190
private theorem box27928_14_gram48_checked : box27928_14_gram48.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram46_right = true :=
  Tree.checkToFrom_close_eq box27928_14_gram48_run (by decide +kernel)

def box27928_14_gram46 : Tree 12 := .split 17 0x94a0a062409194a0a29673a46092a762a062a391409192612190a296a19692616031 1 9 (84681828448088) box27928_14_gram47 box27928_14_gram48
private theorem box27928_14_gram46_checked : box27928_14_gram46.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram45_left = true :=
  Tree.checkToFrom_split_eq box27928_14_gram46_run box27928_14_gram46_left_eq box27928_14_gram46_right_eq box27928_14_gram47_checked box27928_14_gram48_checked

private def box27928_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram45_right.bind (run row27928Orientation.signs 2 0x92102196))).map Grid.toRows)
private def box27928_14_gram49_run0 : Option (Grid 12) := box27928_14_gram49_run0Rows.map Grid.ofRows
private theorem box27928_14_gram49_run0_eq : (box27928_14_gram45_right.bind (run row27928Orientation.signs 2 0x92102196)) = box27928_14_gram49_run0 := by decide +kernel

private theorem box27928_14_gram49_run : box27928_14_gram45_right.bind (run row27928Orientation.signs 2 0x92102196) = box27928_14_gram49_run0 :=
  box27928_14_gram49_run0_eq

def box27928_14_gram49 : Tree 12 := .close 2 0x92102196
private theorem box27928_14_gram49_checked : box27928_14_gram49.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram45_right = true :=
  Tree.checkToFrom_close_eq box27928_14_gram49_run (by decide +kernel)

def box27928_14_gram45 : Tree 12 := .split 18 0x8493439194a0a0626092a091a0819261a02160212190a296a196a2918091926190312190 1 6 (80661896910702) box27928_14_gram46 box27928_14_gram49
private theorem box27928_14_gram45_checked : box27928_14_gram45.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram44_left = true :=
  Tree.checkToFrom_split_eq box27928_14_gram45_run box27928_14_gram45_left_eq box27928_14_gram45_right_eq box27928_14_gram46_checked box27928_14_gram49_checked

private def box27928_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram44_right.bind (run row27928Orientation.signs 4 0x9210219690312190))).map Grid.toRows)
private def box27928_14_gram50_run0 : Option (Grid 12) := box27928_14_gram50_run0Rows.map Grid.ofRows
private theorem box27928_14_gram50_run0_eq : (box27928_14_gram44_right.bind (run row27928Orientation.signs 4 0x9210219690312190)) = box27928_14_gram50_run0 := by decide +kernel

private theorem box27928_14_gram50_run : box27928_14_gram44_right.bind (run row27928Orientation.signs 4 0x9210219690312190) = box27928_14_gram50_run0 :=
  box27928_14_gram50_run0_eq

def box27928_14_gram50 : Tree 12 := .close 4 0x9210219690312190
private theorem box27928_14_gram50_checked : box27928_14_gram50.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box27928_14_gram50_run (by decide +kernel)

def box27928_14_gram44 : Tree 12 := .split 1 0xa196 1 9 (95074690371571) box27928_14_gram45 box27928_14_gram50
private theorem box27928_14_gram44_checked : box27928_14_gram44.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram28_right = true :=
  Tree.checkToFrom_split_eq box27928_14_gram44_run box27928_14_gram44_left_eq box27928_14_gram44_right_eq box27928_14_gram45_checked box27928_14_gram50_checked

def box27928_14_gram28 : Tree 12 := .split 2 0x81939031 1 6 (63367385360038) box27928_14_gram29 box27928_14_gram44
theorem box27928_14_gram28_checked : box27928_14_gram28.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box27928_14_gram28_run box27928_14_gram28_left_eq box27928_14_gram28_right_eq box27928_14_gram29_checked box27928_14_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
