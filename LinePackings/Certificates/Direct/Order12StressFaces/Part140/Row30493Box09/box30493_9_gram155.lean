module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box09.Bounds

/-! # Gram checks for row 30493 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_9_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram154_left.bind (run row30493Orientation.signs 5 0xb0727032312032652153))).map Grid.toRows)
private def box30493_9_gram155_run0 : Option (Grid 12) := box30493_9_gram155_run0Rows.map Grid.ofRows
private theorem box30493_9_gram155_run0_eq : (box30493_9_gram154_left.bind (run row30493Orientation.signs 5 0xb0727032312032652153)) = box30493_9_gram155_run0 := by decide +kernel

private theorem box30493_9_gram155_run : box30493_9_gram154_left.bind (run row30493Orientation.signs 5 0xb0727032312032652153) = box30493_9_gram155_run0 :=
  box30493_9_gram155_run0_eq

private def box30493_9_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram155_run0 0 0 3 5 (-92379220116637) false).map Grid.toRows)
private def box30493_9_gram155_left : Option (Grid 12) := box30493_9_gram155_leftRows.map Grid.ofRows
private theorem box30493_9_gram155_left_eq : splitChild? row30493Orientation.signs box30493_9_gram155_run0 0 0 3 5 (-92379220116637) false = box30493_9_gram155_left := by decide +kernel

private def box30493_9_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram155_run0 0 0 3 5 (-92379220116637) true).map Grid.toRows)
private def box30493_9_gram155_right : Option (Grid 12) := box30493_9_gram155_rightRows.map Grid.ofRows
private theorem box30493_9_gram155_right_eq : splitChild? row30493Orientation.signs box30493_9_gram155_run0 0 0 3 5 (-92379220116637) true = box30493_9_gram155_right := by decide +kernel

private def box30493_9_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram155_left.bind (run row30493Orientation.signs 32 0xa3b5b385a385a583a361a6b0a5b0b8a0b560a3b8a0b8b0a8a086b0758073a06387536072756276b1b371a061a6b0b8a0a680b860b560b160b1a4a184b061a341a041403184bab475b075b1a4a1844392b860b16081608650745084ba549774b5b4758073425374924392b860865074508720549797838073b06387534253439260727562635270325032506176314231403174507430872071204310b075326554938073875343928762756263526152763270325032439150617631423140317120312091853265816398538653715361532153705363529532))).map Grid.toRows)
private def box30493_9_gram156_run0 : Option (Grid 12) := box30493_9_gram156_run0Rows.map Grid.ofRows
private theorem box30493_9_gram156_run0_eq : (box30493_9_gram155_left.bind (run row30493Orientation.signs 32 0xa3b5b385a385a583a361a6b0a5b0b8a0b560a3b8a0b8b0a8a086b0758073a06387536072756276b1b371a061a6b0b8a0a680b860b560b160b1a4a184b061a341a041403184bab475b075b1a4a1844392b860b16081608650745084ba549774b5b4758073425374924392b860865074508720549797838073b06387534253439260727562635270325032506176314231403174507430872071204310b075326554938073875343928762756263526152763270325032439150617631423140317120312091853265816398538653715361532153705363529532)) = box30493_9_gram156_run0 := by decide +kernel

private def box30493_9_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram156_run0.bind (run row30493Orientation.signs 32 0xa3b5b385a385a583a361a6b0a5b0b8a0b560a3b8a0b8b0a8a086b0758073a06387536072756276b1b371a061a6b0b8a0a680b860b560b160b1a4a184b061a341a041403184bab475b075b1a4a1844392b860b16081608650745084ba549774b5b4758073425374924392b860865074508720549797838073b0638753425343926072756263527032503250617631423140317450743087207120))).map Grid.toRows)
private def box30493_9_gram156_run32 : Option (Grid 12) := box30493_9_gram156_run32Rows.map Grid.ofRows
private theorem box30493_9_gram156_run32_eq : (box30493_9_gram156_run0.bind (run row30493Orientation.signs 32 0xa3b5b385a385a583a361a6b0a5b0b8a0b560a3b8a0b8b0a8a086b0758073a06387536072756276b1b371a061a6b0b8a0a680b860b560b160b1a4a184b061a341a041403184bab475b075b1a4a1844392b860b16081608650745084ba549774b5b4758073425374924392b860865074508720549797838073b0638753425343926072756263527032503250617631423140317450743087207120)) = box30493_9_gram156_run32 := by decide +kernel

private def box30493_9_gram156_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram156_run32.bind (run row30493Orientation.signs 32 0xa3b5b385a385a583a361a6b0a5b0b8a0b560a3b8a0b8b0a8a086b0758073a06387536072756276b1b371a061a6b0b8a0a680b860b560b160b1a4a184b061a341a041403184bab475b075b1a4a1844392b860b160816086507450))).map Grid.toRows)
private def box30493_9_gram156_run64 : Option (Grid 12) := box30493_9_gram156_run64Rows.map Grid.ofRows
private theorem box30493_9_gram156_run64_eq : (box30493_9_gram156_run32.bind (run row30493Orientation.signs 32 0xa3b5b385a385a583a361a6b0a5b0b8a0b560a3b8a0b8b0a8a086b0758073a06387536072756276b1b371a061a6b0b8a0a680b860b560b160b1a4a184b061a341a041403184bab475b075b1a4a1844392b860b160816086507450)) = box30493_9_gram156_run64 := by decide +kernel

private def box30493_9_gram156_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram156_run64.bind (run row30493Orientation.signs 13 0xa3b5b385a385a583a361a6b0a5b0b8a0b560a3b8a0b8b0a8a086))).map Grid.toRows)
private def box30493_9_gram156_run96 : Option (Grid 12) := box30493_9_gram156_run96Rows.map Grid.ofRows
private theorem box30493_9_gram156_run96_eq : (box30493_9_gram156_run64.bind (run row30493Orientation.signs 13 0xa3b5b385a385a583a361a6b0a5b0b8a0b560a3b8a0b8b0a8a086)) = box30493_9_gram156_run96 := by decide +kernel

private theorem box30493_9_gram156_run : box30493_9_gram155_left.bind (run row30493Orientation.signs 109 0xa3b5b385a385a583a361a6b0a5b0b8a0b560a3b8a0b8b0a8a086b0758073a06387536072756276b1b371a061a6b0b8a0a680b860b560b160b1a4a184b061a341a041403184bab475b075b1a4a1844392b860b16081608650745084ba549774b5b4758073425374924392b860865074508720549797838073b06387534253439260727562635270325032506176314231403174507430872071204310b075326554938073875343928762756263526152763270325032439150617631423140317120312091853265816398538653715361532153705363529532) = box30493_9_gram156_run96 :=
  run_from_eq row30493Orientation.signs 32 77 0xa3b5b385a385a583a361a6b0a5b0b8a0b560a3b8a0b8b0a8a086b0758073a06387536072756276b1b371a061a6b0b8a0a680b860b560b160b1a4a184b061a341a041403184bab475b075b1a4a1844392b860b16081608650745084ba549774b5b4758073425374924392b860865074508720549797838073b06387534253439260727562635270325032506176314231403174507430872071204310b075326554938073875343928762756263526152763270325032439150617631423140317120312091853265816398538653715361532153705363529532 box30493_9_gram156_run0_eq (run_from_eq row30493Orientation.signs 32 45 0xa3b5b385a385a583a361a6b0a5b0b8a0b560a3b8a0b8b0a8a086b0758073a06387536072756276b1b371a061a6b0b8a0a680b860b560b160b1a4a184b061a341a041403184bab475b075b1a4a1844392b860b16081608650745084ba549774b5b4758073425374924392b860865074508720549797838073b0638753425343926072756263527032503250617631423140317450743087207120 box30493_9_gram156_run32_eq (run_from_eq row30493Orientation.signs 32 13 0xa3b5b385a385a583a361a6b0a5b0b8a0b560a3b8a0b8b0a8a086b0758073a06387536072756276b1b371a061a6b0b8a0a680b860b560b160b1a4a184b061a341a041403184bab475b075b1a4a1844392b860b160816086507450 box30493_9_gram156_run64_eq (box30493_9_gram156_run96_eq)))

def box30493_9_gram156 : Tree 12 := .close 109 0xa3b5b385a385a583a361a6b0a5b0b8a0b560a3b8a0b8b0a8a086b0758073a06387536072756276b1b371a061a6b0b8a0a680b860b560b160b1a4a184b061a341a041403184bab475b075b1a4a1844392b860b16081608650745084ba549774b5b4758073425374924392b860865074508720549797838073b06387534253439260727562635270325032506176314231403174507430872071204310b075326554938073875343928762756263526152763270325032439150617631423140317120312091853265816398538653715361532153705363529532
private theorem box30493_9_gram156_checked : box30493_9_gram156.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram155_left = true :=
  Tree.checkToFrom_close_eq box30493_9_gram156_run (by decide +kernel)

private def box30493_9_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram155_right.bind (run row30493Orientation.signs 2 0x32657153))).map Grid.toRows)
private def box30493_9_gram157_run0 : Option (Grid 12) := box30493_9_gram157_run0Rows.map Grid.ofRows
private theorem box30493_9_gram157_run0_eq : (box30493_9_gram155_right.bind (run row30493Orientation.signs 2 0x32657153)) = box30493_9_gram157_run0 := by decide +kernel

private theorem box30493_9_gram157_run : box30493_9_gram155_right.bind (run row30493Orientation.signs 2 0x32657153) = box30493_9_gram157_run0 :=
  box30493_9_gram157_run0_eq

private def box30493_9_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram157_run0 0 0 2 3 (119713491233546) false).map Grid.toRows)
private def box30493_9_gram157_left : Option (Grid 12) := box30493_9_gram157_leftRows.map Grid.ofRows
private theorem box30493_9_gram157_left_eq : splitChild? row30493Orientation.signs box30493_9_gram157_run0 0 0 2 3 (119713491233546) false = box30493_9_gram157_left := by decide +kernel

private def box30493_9_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram157_run0 0 0 2 3 (119713491233546) true).map Grid.toRows)
private def box30493_9_gram157_right : Option (Grid 12) := box30493_9_gram157_rightRows.map Grid.ofRows
private theorem box30493_9_gram157_right_eq : splitChild? row30493Orientation.signs box30493_9_gram157_run0 0 0 2 3 (119713491233546) true = box30493_9_gram157_right := by decide +kernel

private def box30493_9_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram157_left.bind (run row30493Orientation.signs 5 0x81638653635276327032))).map Grid.toRows)
private def box30493_9_gram158_run0 : Option (Grid 12) := box30493_9_gram158_run0Rows.map Grid.ofRows
private theorem box30493_9_gram158_run0_eq : (box30493_9_gram157_left.bind (run row30493Orientation.signs 5 0x81638653635276327032)) = box30493_9_gram158_run0 := by decide +kernel

private theorem box30493_9_gram158_run : box30493_9_gram157_left.bind (run row30493Orientation.signs 5 0x81638653635276327032) = box30493_9_gram158_run0 :=
  box30493_9_gram158_run0_eq

private def box30493_9_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram158_run0 0 0 3 5 (-80868917907517) false).map Grid.toRows)
private def box30493_9_gram158_left : Option (Grid 12) := box30493_9_gram158_leftRows.map Grid.ofRows
private theorem box30493_9_gram158_left_eq : splitChild? row30493Orientation.signs box30493_9_gram158_run0 0 0 3 5 (-80868917907517) false = box30493_9_gram158_left := by decide +kernel

private def box30493_9_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram158_run0 0 0 3 5 (-80868917907517) true).map Grid.toRows)
private def box30493_9_gram158_right : Option (Grid 12) := box30493_9_gram158_rightRows.map Grid.ofRows
private theorem box30493_9_gram158_right_eq : splitChild? row30493Orientation.signs box30493_9_gram158_run0 0 0 3 5 (-80868917907517) true = box30493_9_gram158_right := by decide +kernel

private def box30493_9_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram158_left.bind (run row30493Orientation.signs 12 0x431060728762403176503120985386532153635295325032))).map Grid.toRows)
private def box30493_9_gram159_run0 : Option (Grid 12) := box30493_9_gram159_run0Rows.map Grid.ofRows
private theorem box30493_9_gram159_run0_eq : (box30493_9_gram158_left.bind (run row30493Orientation.signs 12 0x431060728762403176503120985386532153635295325032)) = box30493_9_gram159_run0 := by decide +kernel

private theorem box30493_9_gram159_run : box30493_9_gram158_left.bind (run row30493Orientation.signs 12 0x431060728762403176503120985386532153635295325032) = box30493_9_gram159_run0 :=
  box30493_9_gram159_run0_eq

private def box30493_9_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram159_run0 0 0 2 3 (111299190011392) false).map Grid.toRows)
private def box30493_9_gram159_left : Option (Grid 12) := box30493_9_gram159_leftRows.map Grid.ofRows
private theorem box30493_9_gram159_left_eq : splitChild? row30493Orientation.signs box30493_9_gram159_run0 0 0 2 3 (111299190011392) false = box30493_9_gram159_left := by decide +kernel

private def box30493_9_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram159_run0 0 0 2 3 (111299190011392) true).map Grid.toRows)
private def box30493_9_gram159_right : Option (Grid 12) := box30493_9_gram159_rightRows.map Grid.ofRows
private theorem box30493_9_gram159_right_eq : splitChild? row30493Orientation.signs box30493_9_gram159_run0 0 0 2 3 (111299190011392) true = box30493_9_gram159_right := by decide +kernel

private def box30493_9_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram159_left.bind (run row30493Orientation.signs 13 0x4031549643924231641060727562763240314392635270324231))).map Grid.toRows)
private def box30493_9_gram160_run0 : Option (Grid 12) := box30493_9_gram160_run0Rows.map Grid.ofRows
private theorem box30493_9_gram160_run0_eq : (box30493_9_gram159_left.bind (run row30493Orientation.signs 13 0x4031549643924231641060727562763240314392635270324231)) = box30493_9_gram160_run0 := by decide +kernel

private theorem box30493_9_gram160_run : box30493_9_gram159_left.bind (run row30493Orientation.signs 13 0x4031549643924231641060727562763240314392635270324231) = box30493_9_gram160_run0 :=
  box30493_9_gram160_run0_eq

private def box30493_9_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram160_run0 0 0 3 5 (-86624069012077) false).map Grid.toRows)
private def box30493_9_gram160_left : Option (Grid 12) := box30493_9_gram160_leftRows.map Grid.ofRows
private theorem box30493_9_gram160_left_eq : splitChild? row30493Orientation.signs box30493_9_gram160_run0 0 0 3 5 (-86624069012077) false = box30493_9_gram160_left := by decide +kernel

private def box30493_9_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram160_run0 0 0 3 5 (-86624069012077) true).map Grid.toRows)
private def box30493_9_gram160_right : Option (Grid 12) := box30493_9_gram160_rightRows.map Grid.ofRows
private theorem box30493_9_gram160_right_eq : splitChild? row30493Orientation.signs box30493_9_gram160_run0 0 0 3 5 (-86624069012077) true = box30493_9_gram160_right := by decide +kernel

private def box30493_9_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram160_left.bind (run row30493Orientation.signs 32 0xa0b6b0a6a086b075a061a6b086b0b8a0a680b560b075a083b061a041b560a3b8b075b1a4a184b163b853b860b560b45084ba5497b475b375b075507374538153615343926072756276325431423140314380b860745031205496b0757493978380735063875386532153635295325032))).map Grid.toRows)
private def box30493_9_gram161_run0 : Option (Grid 12) := box30493_9_gram161_run0Rows.map Grid.ofRows
private theorem box30493_9_gram161_run0_eq : (box30493_9_gram160_left.bind (run row30493Orientation.signs 32 0xa0b6b0a6a086b075a061a6b086b0b8a0a680b560b075a083b061a041b560a3b8b075b1a4a184b163b853b860b560b45084ba5497b475b375b075507374538153615343926072756276325431423140314380b860745031205496b0757493978380735063875386532153635295325032)) = box30493_9_gram161_run0 := by decide +kernel

private def box30493_9_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram161_run0.bind (run row30493Orientation.signs 24 0xa0b6b0a6a086b075a061a6b086b0b8a0a680b560b075a083b061a041b560a3b8b075b1a4a184b163b853b860b560b450))).map Grid.toRows)
private def box30493_9_gram161_run32 : Option (Grid 12) := box30493_9_gram161_run32Rows.map Grid.ofRows
private theorem box30493_9_gram161_run32_eq : (box30493_9_gram161_run0.bind (run row30493Orientation.signs 24 0xa0b6b0a6a086b075a061a6b086b0b8a0a680b560b075a083b061a041b560a3b8b075b1a4a184b163b853b860b560b450)) = box30493_9_gram161_run32 := by decide +kernel

private theorem box30493_9_gram161_run : box30493_9_gram160_left.bind (run row30493Orientation.signs 56 0xa0b6b0a6a086b075a061a6b086b0b8a0a680b560b075a083b061a041b560a3b8b075b1a4a184b163b853b860b560b45084ba5497b475b375b075507374538153615343926072756276325431423140314380b860745031205496b0757493978380735063875386532153635295325032) = box30493_9_gram161_run32 :=
  run_from_eq row30493Orientation.signs 32 24 0xa0b6b0a6a086b075a061a6b086b0b8a0a680b560b075a083b061a041b560a3b8b075b1a4a184b163b853b860b560b45084ba5497b475b375b075507374538153615343926072756276325431423140314380b860745031205496b0757493978380735063875386532153635295325032 box30493_9_gram161_run0_eq (box30493_9_gram161_run32_eq)

def box30493_9_gram161 : Tree 12 := .close 56 0xa0b6b0a6a086b075a061a6b086b0b8a0a680b560b075a083b061a041b560a3b8b075b1a4a184b163b853b860b560b45084ba5497b475b375b075507374538153615343926072756276325431423140314380b860745031205496b0757493978380735063875386532153635295325032
private theorem box30493_9_gram161_checked : box30493_9_gram161.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram160_left = true :=
  Tree.checkToFrom_close_eq box30493_9_gram161_run (by decide +kernel)

private def box30493_9_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram160_right.bind (run row30493Orientation.signs 32 0x81baa1b8b1a4a1b3b1538153b8a0b860b5603120b410b1a4a063b061a041a6b0a680b410b1a4a1b3a0832153a0413120b410a3b8b1a4a184815361532153b860b160312084bab853215360727632b860b450b375b0758073875386536352753250325431))).map Grid.toRows)
private def box30493_9_gram162_run0 : Option (Grid 12) := box30493_9_gram162_run0Rows.map Grid.ofRows
private theorem box30493_9_gram162_run0_eq : (box30493_9_gram160_right.bind (run row30493Orientation.signs 32 0x81baa1b8b1a4a1b3b1538153b8a0b860b5603120b410b1a4a063b061a041a6b0a680b410b1a4a1b3a0832153a0413120b410a3b8b1a4a184815361532153b860b160312084bab853215360727632b860b450b375b0758073875386536352753250325431)) = box30493_9_gram162_run0 := by decide +kernel

private def box30493_9_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram162_run0.bind (run row30493Orientation.signs 18 0x81baa1b8b1a4a1b3b1538153b8a0b860b5603120b410b1a4a063b061a041a6b0a680b410))).map Grid.toRows)
private def box30493_9_gram162_run32 : Option (Grid 12) := box30493_9_gram162_run32Rows.map Grid.ofRows
private theorem box30493_9_gram162_run32_eq : (box30493_9_gram162_run0.bind (run row30493Orientation.signs 18 0x81baa1b8b1a4a1b3b1538153b8a0b860b5603120b410b1a4a063b061a041a6b0a680b410)) = box30493_9_gram162_run32 := by decide +kernel

private theorem box30493_9_gram162_run : box30493_9_gram160_right.bind (run row30493Orientation.signs 50 0x81baa1b8b1a4a1b3b1538153b8a0b860b5603120b410b1a4a063b061a041a6b0a680b410b1a4a1b3a0832153a0413120b410a3b8b1a4a184815361532153b860b160312084bab853215360727632b860b450b375b0758073875386536352753250325431) = box30493_9_gram162_run32 :=
  run_from_eq row30493Orientation.signs 32 18 0x81baa1b8b1a4a1b3b1538153b8a0b860b5603120b410b1a4a063b061a041a6b0a680b410b1a4a1b3a0832153a0413120b410a3b8b1a4a184815361532153b860b160312084bab853215360727632b860b450b375b0758073875386536352753250325431 box30493_9_gram162_run0_eq (box30493_9_gram162_run32_eq)

def box30493_9_gram162 : Tree 12 := .close 50 0x81baa1b8b1a4a1b3b1538153b8a0b860b5603120b410b1a4a063b061a041a6b0a680b410b1a4a1b3a0832153a0413120b410a3b8b1a4a184815361532153b860b160312084bab853215360727632b860b450b375b0758073875386536352753250325431
private theorem box30493_9_gram162_checked : box30493_9_gram162.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram160_right = true :=
  Tree.checkToFrom_close_eq box30493_9_gram162_run (by decide +kernel)

def box30493_9_gram160 : Tree 12 := .split 13 0x4031549643924231641060727562763240314392635270324231 3 5 (-86624069012077) box30493_9_gram161 box30493_9_gram162
private theorem box30493_9_gram160_checked : box30493_9_gram160.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram159_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram160_run box30493_9_gram160_left_eq box30493_9_gram160_right_eq box30493_9_gram161_checked box30493_9_gram162_checked

private def box30493_9_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram159_right.bind (run row30493Orientation.signs 32 0xb0a5a085b075a5b3a583b56363725072756276b1a3b1b371b361b061a0417631a3b871b5b375b1a4a1b3b163b153a341b8608650b4505497b596b975b375b075a184978381738073506398538753615384924392607275627632957142314031745071203120549674939783506387538653215343927562635298327632953270325032423140312130312064104210))).map Grid.toRows)
private def box30493_9_gram163_run0 : Option (Grid 12) := box30493_9_gram163_run0Rows.map Grid.ofRows
private theorem box30493_9_gram163_run0_eq : (box30493_9_gram159_right.bind (run row30493Orientation.signs 32 0xb0a5a085b075a5b3a583b56363725072756276b1a3b1b371b361b061a0417631a3b871b5b375b1a4a1b3b163b153a341b8608650b4505497b596b975b375b075a184978381738073506398538753615384924392607275627632957142314031745071203120549674939783506387538653215343927562635298327632953270325032423140312130312064104210)) = box30493_9_gram163_run0 := by decide +kernel

private def box30493_9_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram163_run0.bind (run row30493Orientation.signs 32 0xb0a5a085b075a5b3a583b56363725072756276b1a3b1b371b361b061a0417631a3b871b5b375b1a4a1b3b163b153a341b8608650b4505497b596b975b375b075a1849783817380735063985387536153))).map Grid.toRows)
private def box30493_9_gram163_run32 : Option (Grid 12) := box30493_9_gram163_run32Rows.map Grid.ofRows
private theorem box30493_9_gram163_run32_eq : (box30493_9_gram163_run0.bind (run row30493Orientation.signs 32 0xb0a5a085b075a5b3a583b56363725072756276b1a3b1b371b361b061a0417631a3b871b5b375b1a4a1b3b163b153a341b8608650b4505497b596b975b375b075a1849783817380735063985387536153)) = box30493_9_gram163_run32 := by decide +kernel

private def box30493_9_gram163_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram163_run32.bind (run row30493Orientation.signs 8 0xb0a5a085b075a5b3a583b56363725072))).map Grid.toRows)
private def box30493_9_gram163_run64 : Option (Grid 12) := box30493_9_gram163_run64Rows.map Grid.ofRows
private theorem box30493_9_gram163_run64_eq : (box30493_9_gram163_run32.bind (run row30493Orientation.signs 8 0xb0a5a085b075a5b3a583b56363725072)) = box30493_9_gram163_run64 := by decide +kernel

private theorem box30493_9_gram163_run : box30493_9_gram159_right.bind (run row30493Orientation.signs 72 0xb0a5a085b075a5b3a583b56363725072756276b1a3b1b371b361b061a0417631a3b871b5b375b1a4a1b3b163b153a341b8608650b4505497b596b975b375b075a184978381738073506398538753615384924392607275627632957142314031745071203120549674939783506387538653215343927562635298327632953270325032423140312130312064104210) = box30493_9_gram163_run64 :=
  run_from_eq row30493Orientation.signs 32 40 0xb0a5a085b075a5b3a583b56363725072756276b1a3b1b371b361b061a0417631a3b871b5b375b1a4a1b3b163b153a341b8608650b4505497b596b975b375b075a184978381738073506398538753615384924392607275627632957142314031745071203120549674939783506387538653215343927562635298327632953270325032423140312130312064104210 box30493_9_gram163_run0_eq (run_from_eq row30493Orientation.signs 32 8 0xb0a5a085b075a5b3a583b56363725072756276b1a3b1b371b361b061a0417631a3b871b5b375b1a4a1b3b163b153a341b8608650b4505497b596b975b375b075a1849783817380735063985387536153 box30493_9_gram163_run32_eq (box30493_9_gram163_run64_eq))

def box30493_9_gram163 : Tree 12 := .close 72 0xb0a5a085b075a5b3a583b56363725072756276b1a3b1b371b361b061a0417631a3b871b5b375b1a4a1b3b163b153a341b8608650b4505497b596b975b375b075a184978381738073506398538753615384924392607275627632957142314031745071203120549674939783506387538653215343927562635298327632953270325032423140312130312064104210
private theorem box30493_9_gram163_checked : box30493_9_gram163.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram159_right = true :=
  Tree.checkToFrom_close_eq box30493_9_gram163_run (by decide +kernel)

def box30493_9_gram159 : Tree 12 := .split 12 0x431060728762403176503120985386532153635295325032 2 3 (111299190011392) box30493_9_gram160 box30493_9_gram163
private theorem box30493_9_gram159_checked : box30493_9_gram159.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram158_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram159_run box30493_9_gram159_left_eq box30493_9_gram159_right_eq box30493_9_gram160_checked box30493_9_gram163_checked

private theorem box30493_9_gram164_run : box30493_9_gram158_right.bind (run row30493Orientation.signs 0 0x0) = box30493_9_gram158_right :=
  run_from_zero row30493Orientation.signs 0 box30493_9_gram158_right

private def box30493_9_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram158_right 0 0 2 3 (111299190011392) false).map Grid.toRows)
private def box30493_9_gram164_left : Option (Grid 12) := box30493_9_gram164_leftRows.map Grid.ofRows
private theorem box30493_9_gram164_left_eq : splitChild? row30493Orientation.signs box30493_9_gram158_right 0 0 2 3 (111299190011392) false = box30493_9_gram164_left := by decide +kernel

private def box30493_9_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram158_right 0 0 2 3 (111299190011392) true).map Grid.toRows)
private def box30493_9_gram164_right : Option (Grid 12) := box30493_9_gram164_rightRows.map Grid.ofRows
private theorem box30493_9_gram164_right_eq : splitChild? row30493Orientation.signs box30493_9_gram158_right 0 0 2 3 (111299190011392) true = box30493_9_gram164_right := by decide +kernel

private def box30493_9_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram164_left.bind (run row30493Orientation.signs 27 0x6410849243829571403131204210615321534031312082532153827387538760763071203120b3758653215363526052753270325032))).map Grid.toRows)
private def box30493_9_gram165_run0 : Option (Grid 12) := box30493_9_gram165_run0Rows.map Grid.ofRows
private theorem box30493_9_gram165_run0_eq : (box30493_9_gram164_left.bind (run row30493Orientation.signs 27 0x6410849243829571403131204210615321534031312082532153827387538760763071203120b3758653215363526052753270325032)) = box30493_9_gram165_run0 := by decide +kernel

private theorem box30493_9_gram165_run : box30493_9_gram164_left.bind (run row30493Orientation.signs 27 0x6410849243829571403131204210615321534031312082532153827387538760763071203120b3758653215363526052753270325032) = box30493_9_gram165_run0 :=
  box30493_9_gram165_run0_eq

private def box30493_9_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram165_run0 0 0 3 5 (-75113766802957) false).map Grid.toRows)
private def box30493_9_gram165_left : Option (Grid 12) := box30493_9_gram165_leftRows.map Grid.ofRows
private theorem box30493_9_gram165_left_eq : splitChild? row30493Orientation.signs box30493_9_gram165_run0 0 0 3 5 (-75113766802957) false = box30493_9_gram165_left := by decide +kernel

private def box30493_9_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram165_run0 0 0 3 5 (-75113766802957) true).map Grid.toRows)
private def box30493_9_gram165_right : Option (Grid 12) := box30493_9_gram165_rightRows.map Grid.ofRows
private theorem box30493_9_gram165_right_eq : splitChild? row30493Orientation.signs box30493_9_gram165_run0 0 0 3 5 (-75113766802957) true = box30493_9_gram165_right := by decide +kernel

private def box30493_9_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram165_left.bind (run row30493Orientation.signs 32 0xb0a6b086a086a061a6b086b0b8a0a680b0a8a087a085a5b3a063a3b1a581a761a061a6b0b1a4a1b3a083b16381536153a0414031a680b45071203120a3b8a1b3b163b853b15361532153439254314231b8603120a3b85497b375b075a1847493978376838073b85398538753865376538153215363526052953275325032))).map Grid.toRows)
private def box30493_9_gram166_run0 : Option (Grid 12) := box30493_9_gram166_run0Rows.map Grid.ofRows
private theorem box30493_9_gram166_run0_eq : (box30493_9_gram165_left.bind (run row30493Orientation.signs 32 0xb0a6b086a086a061a6b086b0b8a0a680b0a8a087a085a5b3a063a3b1a581a761a061a6b0b1a4a1b3a083b16381536153a0414031a680b45071203120a3b8a1b3b163b853b15361532153439254314231b8603120a3b85497b375b075a1847493978376838073b85398538753865376538153215363526052953275325032)) = box30493_9_gram166_run0 := by decide +kernel

private def box30493_9_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram166_run0.bind (run row30493Orientation.signs 31 0xb0a6b086a086a061a6b086b0b8a0a680b0a8a087a085a5b3a063a3b1a581a761a061a6b0b1a4a1b3a083b16381536153a0414031a680b45071203120a3b8))).map Grid.toRows)
private def box30493_9_gram166_run32 : Option (Grid 12) := box30493_9_gram166_run32Rows.map Grid.ofRows
private theorem box30493_9_gram166_run32_eq : (box30493_9_gram166_run0.bind (run row30493Orientation.signs 31 0xb0a6b086a086a061a6b086b0b8a0a680b0a8a087a085a5b3a063a3b1a581a761a061a6b0b1a4a1b3a083b16381536153a0414031a680b45071203120a3b8)) = box30493_9_gram166_run32 := by decide +kernel

private theorem box30493_9_gram166_run : box30493_9_gram165_left.bind (run row30493Orientation.signs 63 0xb0a6b086a086a061a6b086b0b8a0a680b0a8a087a085a5b3a063a3b1a581a761a061a6b0b1a4a1b3a083b16381536153a0414031a680b45071203120a3b8a1b3b163b853b15361532153439254314231b8603120a3b85497b375b075a1847493978376838073b85398538753865376538153215363526052953275325032) = box30493_9_gram166_run32 :=
  run_from_eq row30493Orientation.signs 32 31 0xb0a6b086a086a061a6b086b0b8a0a680b0a8a087a085a5b3a063a3b1a581a761a061a6b0b1a4a1b3a083b16381536153a0414031a680b45071203120a3b8a1b3b163b853b15361532153439254314231b8603120a3b85497b375b075a1847493978376838073b85398538753865376538153215363526052953275325032 box30493_9_gram166_run0_eq (box30493_9_gram166_run32_eq)

def box30493_9_gram166 : Tree 12 := .close 63 0xb0a6b086a086a061a6b086b0b8a0a680b0a8a087a085a5b3a063a3b1a581a761a061a6b0b1a4a1b3a083b16381536153a0414031a680b45071203120a3b8a1b3b163b853b15361532153439254314231b8603120a3b85497b375b075a1847493978376838073b85398538753865376538153215363526052953275325032
private theorem box30493_9_gram166_checked : box30493_9_gram166.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram165_left = true :=
  Tree.checkToFrom_close_eq box30493_9_gram166_run (by decide +kernel)

private def box30493_9_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram165_right.bind (run row30493Orientation.signs 32 0x81baa1b771b5b1a4a761b531a6b0b8a0b8608120b496b1a4b061a04171206410b496b975b1a4a1b39783a0839853b1538153615321534051403131206410a3b8b496b975b375b075a18497837683807398639563b8538753865382538153615321536352605275325032))).map Grid.toRows)
private def box30493_9_gram167_run0 : Option (Grid 12) := box30493_9_gram167_run0Rows.map Grid.ofRows
private theorem box30493_9_gram167_run0_eq : (box30493_9_gram165_right.bind (run row30493Orientation.signs 32 0x81baa1b771b5b1a4a761b531a6b0b8a0b8608120b496b1a4b061a04171206410b496b975b1a4a1b39783a0839853b1538153615321534051403131206410a3b8b496b975b375b075a18497837683807398639563b8538753865382538153615321536352605275325032)) = box30493_9_gram167_run0 := by decide +kernel

private def box30493_9_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram167_run0.bind (run row30493Orientation.signs 21 0x81baa1b771b5b1a4a761b531a6b0b8a0b8608120b496b1a4b061a04171206410b496b975b1a4a1b39783))).map Grid.toRows)
private def box30493_9_gram167_run32 : Option (Grid 12) := box30493_9_gram167_run32Rows.map Grid.ofRows
private theorem box30493_9_gram167_run32_eq : (box30493_9_gram167_run0.bind (run row30493Orientation.signs 21 0x81baa1b771b5b1a4a761b531a6b0b8a0b8608120b496b1a4b061a04171206410b496b975b1a4a1b39783)) = box30493_9_gram167_run32 := by decide +kernel

private theorem box30493_9_gram167_run : box30493_9_gram165_right.bind (run row30493Orientation.signs 53 0x81baa1b771b5b1a4a761b531a6b0b8a0b8608120b496b1a4b061a04171206410b496b975b1a4a1b39783a0839853b1538153615321534051403131206410a3b8b496b975b375b075a18497837683807398639563b8538753865382538153615321536352605275325032) = box30493_9_gram167_run32 :=
  run_from_eq row30493Orientation.signs 32 21 0x81baa1b771b5b1a4a761b531a6b0b8a0b8608120b496b1a4b061a04171206410b496b975b1a4a1b39783a0839853b1538153615321534051403131206410a3b8b496b975b375b075a18497837683807398639563b8538753865382538153615321536352605275325032 box30493_9_gram167_run0_eq (box30493_9_gram167_run32_eq)

def box30493_9_gram167 : Tree 12 := .close 53 0x81baa1b771b5b1a4a761b531a6b0b8a0b8608120b496b1a4b061a04171206410b496b975b1a4a1b39783a0839853b1538153615321534051403131206410a3b8b496b975b375b075a18497837683807398639563b8538753865382538153615321536352605275325032
private theorem box30493_9_gram167_checked : box30493_9_gram167.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram165_right = true :=
  Tree.checkToFrom_close_eq box30493_9_gram167_run (by decide +kernel)

def box30493_9_gram165 : Tree 12 := .split 27 0x6410849243829571403131204210615321534031312082532153827387538760763071203120b3758653215363526052753270325032 3 5 (-75113766802957) box30493_9_gram166 box30493_9_gram167
private theorem box30493_9_gram165_checked : box30493_9_gram165.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram164_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram165_run box30493_9_gram165_left_eq box30493_9_gram165_right_eq box30493_9_gram166_checked box30493_9_gram167_checked

private def box30493_9_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram164_right.bind (run row30493Orientation.signs 32 0xb1a4b475a1847492439284bab4754253749243925431438074508073425343925431403187208073b85342534392872043105497b375749397838073985387534253815343927562763250328751953142317650712031204310507381532153635295327532703221303120))).map Grid.toRows)
private def box30493_9_gram168_run0 : Option (Grid 12) := box30493_9_gram168_run0Rows.map Grid.ofRows
private theorem box30493_9_gram168_run0_eq : (box30493_9_gram164_right.bind (run row30493Orientation.signs 32 0xb1a4b475a1847492439284bab4754253749243925431438074508073425343925431403187208073b85342534392872043105497b375749397838073985387534253815343927562763250328751953142317650712031204310507381532153635295327532703221303120)) = box30493_9_gram168_run0 := by decide +kernel

private def box30493_9_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram168_run0.bind (run row30493Orientation.signs 22 0xb1a4b475a1847492439284bab4754253749243925431438074508073425343925431403187208073b8534253))).map Grid.toRows)
private def box30493_9_gram168_run32 : Option (Grid 12) := box30493_9_gram168_run32Rows.map Grid.ofRows
private theorem box30493_9_gram168_run32_eq : (box30493_9_gram168_run0.bind (run row30493Orientation.signs 22 0xb1a4b475a1847492439284bab4754253749243925431438074508073425343925431403187208073b8534253)) = box30493_9_gram168_run32 := by decide +kernel

private theorem box30493_9_gram168_run : box30493_9_gram164_right.bind (run row30493Orientation.signs 54 0xb1a4b475a1847492439284bab4754253749243925431438074508073425343925431403187208073b85342534392872043105497b375749397838073985387534253815343927562763250328751953142317650712031204310507381532153635295327532703221303120) = box30493_9_gram168_run32 :=
  run_from_eq row30493Orientation.signs 32 22 0xb1a4b475a1847492439284bab4754253749243925431438074508073425343925431403187208073b85342534392872043105497b375749397838073985387534253815343927562763250328751953142317650712031204310507381532153635295327532703221303120 box30493_9_gram168_run0_eq (box30493_9_gram168_run32_eq)

private def box30493_9_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram168_run32 0 0 3 5 (-75113766802957) false).map Grid.toRows)
private def box30493_9_gram168_left : Option (Grid 12) := box30493_9_gram168_leftRows.map Grid.ofRows
private theorem box30493_9_gram168_left_eq : splitChild? row30493Orientation.signs box30493_9_gram168_run32 0 0 3 5 (-75113766802957) false = box30493_9_gram168_left := by decide +kernel

private def box30493_9_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram168_run32 0 0 3 5 (-75113766802957) true).map Grid.toRows)
private def box30493_9_gram168_right : Option (Grid 12) := box30493_9_gram168_rightRows.map Grid.ofRows
private theorem box30493_9_gram168_right_eq : splitChild? row30493Orientation.signs box30493_9_gram168_run32 0 0 3 5 (-75113766802957) true = box30493_9_gram168_right := by decide +kernel

private def box30493_9_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram168_left.bind (run row30493Orientation.signs 32 0x81baa1b771b6b1a4a1b3a783b163b853715361536372756276b1a3b1b361b410b375b1a4a1b3b16381536153756276323120b410a3b8b375b075b1a4a1b3b563b163b8536153215363525032a341))).map Grid.toRows)
private def box30493_9_gram169_run0 : Option (Grid 12) := box30493_9_gram169_run0Rows.map Grid.ofRows
private theorem box30493_9_gram169_run0_eq : (box30493_9_gram168_left.bind (run row30493Orientation.signs 32 0x81baa1b771b6b1a4a1b3a783b163b853715361536372756276b1a3b1b361b410b375b1a4a1b3b16381536153756276323120b410a3b8b375b075b1a4a1b3b563b163b8536153215363525032a341)) = box30493_9_gram169_run0 := by decide +kernel

private def box30493_9_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram169_run0.bind (run row30493Orientation.signs 7 0x81baa1b771b6b1a4a1b3a783b163))).map Grid.toRows)
private def box30493_9_gram169_run32 : Option (Grid 12) := box30493_9_gram169_run32Rows.map Grid.ofRows
private theorem box30493_9_gram169_run32_eq : (box30493_9_gram169_run0.bind (run row30493Orientation.signs 7 0x81baa1b771b6b1a4a1b3a783b163)) = box30493_9_gram169_run32 := by decide +kernel

private theorem box30493_9_gram169_run : box30493_9_gram168_left.bind (run row30493Orientation.signs 39 0x81baa1b771b6b1a4a1b3a783b163b853715361536372756276b1a3b1b361b410b375b1a4a1b3b16381536153756276323120b410a3b8b375b075b1a4a1b3b563b163b8536153215363525032a341) = box30493_9_gram169_run32 :=
  run_from_eq row30493Orientation.signs 32 7 0x81baa1b771b6b1a4a1b3a783b163b853715361536372756276b1a3b1b361b410b375b1a4a1b3b16381536153756276323120b410a3b8b375b075b1a4a1b3b563b163b8536153215363525032a341 box30493_9_gram169_run0_eq (box30493_9_gram169_run32_eq)

def box30493_9_gram169 : Tree 12 := .close 39 0x81baa1b771b6b1a4a1b3a783b163b853715361536372756276b1a3b1b361b410b375b1a4a1b3b16381536153756276323120b410a3b8b375b075b1a4a1b3b563b163b8536153215363525032a341
private theorem box30493_9_gram169_checked : box30493_9_gram169.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram168_left = true :=
  Tree.checkToFrom_close_eq box30493_9_gram169_run (by decide +kernel)

private def box30493_9_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram168_right.bind (run row30493Orientation.signs 32 0x31b6b375b1a461536372756276b17631b53171203120b41071b5b375b075b1a4a1b3b563b163b061b410a3b8b375b075b1a4a1b3b163615321536352605275325032a341))).map Grid.toRows)
private def box30493_9_gram170_run0 : Option (Grid 12) := box30493_9_gram170_run0Rows.map Grid.ofRows
private theorem box30493_9_gram170_run0_eq : (box30493_9_gram168_right.bind (run row30493Orientation.signs 32 0x31b6b375b1a461536372756276b17631b53171203120b41071b5b375b075b1a4a1b3b563b163b061b410a3b8b375b075b1a4a1b3b163615321536352605275325032a341)) = box30493_9_gram170_run0 := by decide +kernel

private def box30493_9_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram170_run0.bind (run row30493Orientation.signs 2 0x31b6b375))).map Grid.toRows)
private def box30493_9_gram170_run32 : Option (Grid 12) := box30493_9_gram170_run32Rows.map Grid.ofRows
private theorem box30493_9_gram170_run32_eq : (box30493_9_gram170_run0.bind (run row30493Orientation.signs 2 0x31b6b375)) = box30493_9_gram170_run32 := by decide +kernel

private theorem box30493_9_gram170_run : box30493_9_gram168_right.bind (run row30493Orientation.signs 34 0x31b6b375b1a461536372756276b17631b53171203120b41071b5b375b075b1a4a1b3b563b163b061b410a3b8b375b075b1a4a1b3b163615321536352605275325032a341) = box30493_9_gram170_run32 :=
  run_from_eq row30493Orientation.signs 32 2 0x31b6b375b1a461536372756276b17631b53171203120b41071b5b375b075b1a4a1b3b563b163b061b410a3b8b375b075b1a4a1b3b163615321536352605275325032a341 box30493_9_gram170_run0_eq (box30493_9_gram170_run32_eq)

def box30493_9_gram170 : Tree 12 := .close 34 0x31b6b375b1a461536372756276b17631b53171203120b41071b5b375b075b1a4a1b3b563b163b061b410a3b8b375b075b1a4a1b3b163615321536352605275325032a341
private theorem box30493_9_gram170_checked : box30493_9_gram170.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram168_right = true :=
  Tree.checkToFrom_close_eq box30493_9_gram170_run (by decide +kernel)

def box30493_9_gram168 : Tree 12 := .split 54 0xb1a4b475a1847492439284bab4754253749243925431438074508073425343925431403187208073b85342534392872043105497b375749397838073985387534253815343927562763250328751953142317650712031204310507381532153635295327532703221303120 3 5 (-75113766802957) box30493_9_gram169 box30493_9_gram170
private theorem box30493_9_gram168_checked : box30493_9_gram168.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram164_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram168_run box30493_9_gram168_left_eq box30493_9_gram168_right_eq box30493_9_gram169_checked box30493_9_gram170_checked

def box30493_9_gram164 : Tree 12 := .split 0 0x0 2 3 (111299190011392) box30493_9_gram165 box30493_9_gram168
private theorem box30493_9_gram164_checked : box30493_9_gram164.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram158_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram164_run box30493_9_gram164_left_eq box30493_9_gram164_right_eq box30493_9_gram165_checked box30493_9_gram168_checked

def box30493_9_gram158 : Tree 12 := .split 5 0x81638653635276327032 3 5 (-80868917907517) box30493_9_gram159 box30493_9_gram164
private theorem box30493_9_gram158_checked : box30493_9_gram158.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram157_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram158_run box30493_9_gram158_left_eq box30493_9_gram158_right_eq box30493_9_gram159_checked box30493_9_gram164_checked

private def box30493_9_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram157_right.bind (run row30493Orientation.signs 32 0x10b661858165b1a4a1b361b38173b073b163875375625362863276b163b1b371b361b061b41071b5b075b1a4a1b3b163b596b975b475b375b1a497837492607275629571a341763154319231b4507450872043105497b596b975b075a184809397839853875342538153849243925072876275626152913295717631923142319031403174217120312042108163b063865321539072635298329532913270325032403121303120))).map Grid.toRows)
private def box30493_9_gram171_run0 : Option (Grid 12) := box30493_9_gram171_run0Rows.map Grid.ofRows
private theorem box30493_9_gram171_run0_eq : (box30493_9_gram157_right.bind (run row30493Orientation.signs 32 0x10b661858165b1a4a1b361b38173b073b163875375625362863276b163b1b371b361b061b41071b5b075b1a4a1b3b163b596b975b475b375b1a497837492607275629571a341763154319231b4507450872043105497b596b975b075a184809397839853875342538153849243925072876275626152913295717631923142319031403174217120312042108163b063865321539072635298329532913270325032403121303120)) = box30493_9_gram171_run0 := by decide +kernel

private def box30493_9_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram171_run0.bind (run row30493Orientation.signs 32 0x10b661858165b1a4a1b361b38173b073b163875375625362863276b163b1b371b361b061b41071b5b075b1a4a1b3b163b596b975b475b375b1a497837492607275629571a341763154319231b4507450872043105497b596b975b075a18480939783985387534253))).map Grid.toRows)
private def box30493_9_gram171_run32 : Option (Grid 12) := box30493_9_gram171_run32Rows.map Grid.ofRows
private theorem box30493_9_gram171_run32_eq : (box30493_9_gram171_run0.bind (run row30493Orientation.signs 32 0x10b661858165b1a4a1b361b38173b073b163875375625362863276b163b1b371b361b061b41071b5b075b1a4a1b3b163b596b975b475b375b1a497837492607275629571a341763154319231b4507450872043105497b596b975b075a18480939783985387534253)) = box30493_9_gram171_run32 := by decide +kernel

private def box30493_9_gram171_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram171_run32.bind (run row30493Orientation.signs 20 0x10b661858165b1a4a1b361b38173b073b163875375625362863276b163b1b371b361b061b41071b5))).map Grid.toRows)
private def box30493_9_gram171_run64 : Option (Grid 12) := box30493_9_gram171_run64Rows.map Grid.ofRows
private theorem box30493_9_gram171_run64_eq : (box30493_9_gram171_run32.bind (run row30493Orientation.signs 20 0x10b661858165b1a4a1b361b38173b073b163875375625362863276b163b1b371b361b061b41071b5)) = box30493_9_gram171_run64 := by decide +kernel

private theorem box30493_9_gram171_run : box30493_9_gram157_right.bind (run row30493Orientation.signs 84 0x10b661858165b1a4a1b361b38173b073b163875375625362863276b163b1b371b361b061b41071b5b075b1a4a1b3b163b596b975b475b375b1a497837492607275629571a341763154319231b4507450872043105497b596b975b075a184809397839853875342538153849243925072876275626152913295717631923142319031403174217120312042108163b063865321539072635298329532913270325032403121303120) = box30493_9_gram171_run64 :=
  run_from_eq row30493Orientation.signs 32 52 0x10b661858165b1a4a1b361b38173b073b163875375625362863276b163b1b371b361b061b41071b5b075b1a4a1b3b163b596b975b475b375b1a497837492607275629571a341763154319231b4507450872043105497b596b975b075a184809397839853875342538153849243925072876275626152913295717631923142319031403174217120312042108163b063865321539072635298329532913270325032403121303120 box30493_9_gram171_run0_eq (run_from_eq row30493Orientation.signs 32 20 0x10b661858165b1a4a1b361b38173b073b163875375625362863276b163b1b371b361b061b41071b5b075b1a4a1b3b163b596b975b475b375b1a497837492607275629571a341763154319231b4507450872043105497b596b975b075a18480939783985387534253 box30493_9_gram171_run32_eq (box30493_9_gram171_run64_eq))

def box30493_9_gram171 : Tree 12 := .close 84 0x10b661858165b1a4a1b361b38173b073b163875375625362863276b163b1b371b361b061b41071b5b075b1a4a1b3b163b596b975b475b375b1a497837492607275629571a341763154319231b4507450872043105497b596b975b075a184809397839853875342538153849243925072876275626152913295717631923142319031403174217120312042108163b063865321539072635298329532913270325032403121303120
private theorem box30493_9_gram171_checked : box30493_9_gram171.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram157_right = true :=
  Tree.checkToFrom_close_eq box30493_9_gram171_run (by decide +kernel)

def box30493_9_gram157 : Tree 12 := .split 2 0x32657153 2 3 (119713491233546) box30493_9_gram158 box30493_9_gram171
private theorem box30493_9_gram157_checked : box30493_9_gram157.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram155_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram157_run box30493_9_gram157_left_eq box30493_9_gram157_right_eq box30493_9_gram158_checked box30493_9_gram171_checked

def box30493_9_gram155 : Tree 12 := .split 5 0xb0727032312032652153 3 5 (-92379220116637) box30493_9_gram156 box30493_9_gram157
theorem box30493_9_gram155_checked : box30493_9_gram155.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram154_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram155_run box30493_9_gram155_left_eq box30493_9_gram155_right_eq box30493_9_gram156_checked box30493_9_gram157_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
