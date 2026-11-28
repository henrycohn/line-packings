module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.Bounds

/-! # Gram checks for row 30493 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram21_right.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_10_gram51_run0 : Option (Grid 12) := box30493_10_gram51_run0Rows.map Grid.ofRows
private theorem box30493_10_gram51_run0_eq : (box30493_10_gram21_right.bind (run row30493Orientation.signs 1 0x7032)) = box30493_10_gram51_run0 := by decide +kernel

private theorem box30493_10_gram51_run : box30493_10_gram21_right.bind (run row30493Orientation.signs 1 0x7032) = box30493_10_gram51_run0 :=
  box30493_10_gram51_run0_eq

private def box30493_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram51_run0 0 0 3 5 (-104663326036355) false).map Grid.toRows)
private def box30493_10_gram51_left : Option (Grid 12) := box30493_10_gram51_leftRows.map Grid.ofRows
private theorem box30493_10_gram51_left_eq : splitChild? row30493Orientation.signs box30493_10_gram51_run0 0 0 3 5 (-104663326036355) false = box30493_10_gram51_left := by decide +kernel

private def box30493_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram51_run0 0 0 3 5 (-104663326036355) true).map Grid.toRows)
private def box30493_10_gram51_right : Option (Grid 12) := box30493_10_gram51_rightRows.map Grid.ofRows
private theorem box30493_10_gram51_right_eq : splitChild? row30493Orientation.signs box30493_10_gram51_run0 0 0 3 5 (-104663326036355) true = box30493_10_gram51_right := by decide +kernel

private def box30493_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram51_left.bind (run row30493Orientation.signs 14 0x54966410605250616152403176503120865371532153635295325032))).map Grid.toRows)
private def box30493_10_gram52_run0 : Option (Grid 12) := box30493_10_gram52_run0Rows.map Grid.ofRows
private theorem box30493_10_gram52_run0_eq : (box30493_10_gram51_left.bind (run row30493Orientation.signs 14 0x54966410605250616152403176503120865371532153635295325032)) = box30493_10_gram52_run0 := by decide +kernel

private theorem box30493_10_gram52_run : box30493_10_gram51_left.bind (run row30493Orientation.signs 14 0x54966410605250616152403176503120865371532153635295325032) = box30493_10_gram52_run0 :=
  box30493_10_gram52_run0_eq

private def box30493_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram52_run0 0 0 2 3 (92925723793107) false).map Grid.toRows)
private def box30493_10_gram52_left : Option (Grid 12) := box30493_10_gram52_leftRows.map Grid.ofRows
private theorem box30493_10_gram52_left_eq : splitChild? row30493Orientation.signs box30493_10_gram52_run0 0 0 2 3 (92925723793107) false = box30493_10_gram52_left := by decide +kernel

private def box30493_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram52_run0 0 0 2 3 (92925723793107) true).map Grid.toRows)
private def box30493_10_gram52_right : Option (Grid 12) := box30493_10_gram52_rightRows.map Grid.ofRows
private theorem box30493_10_gram52_right_eq : splitChild? row30493Orientation.signs box30493_10_gram52_run0 0 0 2 3 (92925723793107) true = box30493_10_gram52_right := by decide +kernel

private def box30493_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram52_left.bind (run row30493Orientation.signs 16 0x4031743064104392423140314392423171204310439287627032503242313120))).map Grid.toRows)
private def box30493_10_gram53_run0 : Option (Grid 12) := box30493_10_gram53_run0Rows.map Grid.ofRows
private theorem box30493_10_gram53_run0_eq : (box30493_10_gram52_left.bind (run row30493Orientation.signs 16 0x4031743064104392423140314392423171204310439287627032503242313120)) = box30493_10_gram53_run0 := by decide +kernel

private theorem box30493_10_gram53_run : box30493_10_gram52_left.bind (run row30493Orientation.signs 16 0x4031743064104392423140314392423171204310439287627032503242313120) = box30493_10_gram53_run0 :=
  box30493_10_gram53_run0_eq

private def box30493_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram53_run0 0 0 3 5 (-110396012262934) false).map Grid.toRows)
private def box30493_10_gram53_left : Option (Grid 12) := box30493_10_gram53_leftRows.map Grid.ofRows
private theorem box30493_10_gram53_left_eq : splitChild? row30493Orientation.signs box30493_10_gram53_run0 0 0 3 5 (-110396012262934) false = box30493_10_gram53_left := by decide +kernel

private def box30493_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram53_run0 0 0 3 5 (-110396012262934) true).map Grid.toRows)
private def box30493_10_gram53_right : Option (Grid 12) := box30493_10_gram53_rightRows.map Grid.ofRows
private theorem box30493_10_gram53_right_eq : splitChild? row30493Orientation.signs box30493_10_gram53_run0 0 0 3 5 (-110396012262934) true = box30493_10_gram53_right := by decide +kernel

private def box30493_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram53_left.bind (run row30493Orientation.signs 32 0x80bab075a061a6b0b860b560a0b8b0a8a085b075a5847562a0415480b860b560865084ba4085b475b075a184768381738073875350615480b860b56084bab475b0758653745343926072756261527632547150616351753174314231b860b560745031205496b075807387538653715361532153635260529532503263517531))).map Grid.toRows)
private def box30493_10_gram54_run0 : Option (Grid 12) := box30493_10_gram54_run0Rows.map Grid.ofRows
private theorem box30493_10_gram54_run0_eq : (box30493_10_gram53_left.bind (run row30493Orientation.signs 32 0x80bab075a061a6b0b860b560a0b8b0a8a085b075a5847562a0415480b860b560865084ba4085b475b075a184768381738073875350615480b860b56084bab475b0758653745343926072756261527632547150616351753174314231b860b560745031205496b075807387538653715361532153635260529532503263517531)) = box30493_10_gram54_run0 := by decide +kernel

private def box30493_10_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram54_run0.bind (run row30493Orientation.signs 32 0x80bab075a061a6b0b860b560a0b8b0a8a085b075a5847562a0415480b860b560865084ba4085b475b075a184768381738073875350615480b860b56084bab475))).map Grid.toRows)
private def box30493_10_gram54_run32 : Option (Grid 12) := box30493_10_gram54_run32Rows.map Grid.ofRows
private theorem box30493_10_gram54_run32_eq : (box30493_10_gram54_run0.bind (run row30493Orientation.signs 32 0x80bab075a061a6b0b860b560a0b8b0a8a085b075a5847562a0415480b860b560865084ba4085b475b075a184768381738073875350615480b860b56084bab475)) = box30493_10_gram54_run32 := by decide +kernel

private theorem box30493_10_gram54_run : box30493_10_gram53_left.bind (run row30493Orientation.signs 64 0x80bab075a061a6b0b860b560a0b8b0a8a085b075a5847562a0415480b860b560865084ba4085b475b075a184768381738073875350615480b860b56084bab475b0758653745343926072756261527632547150616351753174314231b860b560745031205496b075807387538653715361532153635260529532503263517531) = box30493_10_gram54_run32 :=
  run_from_eq row30493Orientation.signs 32 32 0x80bab075a061a6b0b860b560a0b8b0a8a085b075a5847562a0415480b860b560865084ba4085b475b075a184768381738073875350615480b860b56084bab475b0758653745343926072756261527632547150616351753174314231b860b560745031205496b075807387538653715361532153635260529532503263517531 box30493_10_gram54_run0_eq (box30493_10_gram54_run32_eq)

def box30493_10_gram54 : Tree 12 := .close 64 0x80bab075a061a6b0b860b560a0b8b0a8a085b075a5847562a0415480b860b560865084ba4085b475b075a184768381738073875350615480b860b56084bab475b0758653745343926072756261527632547150616351753174314231b860b560745031205496b075807387538653715361532153635260529532503263517531
private theorem box30493_10_gram54_checked : box30493_10_gram54.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram53_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram54_run (by decide +kernel)

private def box30493_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram53_right.bind (run row30493Orientation.signs 18 0x745054977450549774505471b8608650b075978380739853875360727562763274536352))).map Grid.toRows)
private def box30493_10_gram55_run0 : Option (Grid 12) := box30493_10_gram55_run0Rows.map Grid.ofRows
private theorem box30493_10_gram55_run0_eq : (box30493_10_gram53_right.bind (run row30493Orientation.signs 18 0x745054977450549774505471b8608650b075978380739853875360727562763274536352)) = box30493_10_gram55_run0 := by decide +kernel

private theorem box30493_10_gram55_run : box30493_10_gram53_right.bind (run row30493Orientation.signs 18 0x745054977450549774505471b8608650b075978380739853875360727562763274536352) = box30493_10_gram55_run0 :=
  box30493_10_gram55_run0_eq

private def box30493_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram55_run0 0 0 2 3 (88031437726760) false).map Grid.toRows)
private def box30493_10_gram55_left : Option (Grid 12) := box30493_10_gram55_leftRows.map Grid.ofRows
private theorem box30493_10_gram55_left_eq : splitChild? row30493Orientation.signs box30493_10_gram55_run0 0 0 2 3 (88031437726760) false = box30493_10_gram55_left := by decide +kernel

private def box30493_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram55_run0 0 0 2 3 (88031437726760) true).map Grid.toRows)
private def box30493_10_gram55_right : Option (Grid 12) := box30493_10_gram55_rightRows.map Grid.ofRows
private theorem box30493_10_gram55_right_eq : splitChild? row30493Orientation.signs box30493_10_gram55_run0 0 0 2 3 (88031437726760) true = box30493_10_gram55_right := by decide +kernel

private def box30493_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram55_left.bind (run row30493Orientation.signs 32 0x81baa184b860b16084ba81bab475b075a1b3b1535480b860b560b160745084baa3b874b5b475b375b07581735471b860b560865074507120b0758073875360527532703250323120))).map Grid.toRows)
private def box30493_10_gram56_run0 : Option (Grid 12) := box30493_10_gram56_run0Rows.map Grid.ofRows
private theorem box30493_10_gram56_run0_eq : (box30493_10_gram55_left.bind (run row30493Orientation.signs 32 0x81baa184b860b16084ba81bab475b075a1b3b1535480b860b560b160745084baa3b874b5b475b375b07581735471b860b560865074507120b0758073875360527532703250323120)) = box30493_10_gram56_run0 := by decide +kernel

private def box30493_10_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram56_run0.bind (run row30493Orientation.signs 4 0x81baa184b860b160))).map Grid.toRows)
private def box30493_10_gram56_run32 : Option (Grid 12) := box30493_10_gram56_run32Rows.map Grid.ofRows
private theorem box30493_10_gram56_run32_eq : (box30493_10_gram56_run0.bind (run row30493Orientation.signs 4 0x81baa184b860b160)) = box30493_10_gram56_run32 := by decide +kernel

private theorem box30493_10_gram56_run : box30493_10_gram55_left.bind (run row30493Orientation.signs 36 0x81baa184b860b16084ba81bab475b075a1b3b1535480b860b560b160745084baa3b874b5b475b375b07581735471b860b560865074507120b0758073875360527532703250323120) = box30493_10_gram56_run32 :=
  run_from_eq row30493Orientation.signs 32 4 0x81baa184b860b16084ba81bab475b075a1b3b1535480b860b560b160745084baa3b874b5b475b375b07581735471b860b560865074507120b0758073875360527532703250323120 box30493_10_gram56_run0_eq (box30493_10_gram56_run32_eq)

def box30493_10_gram56 : Tree 12 := .close 36 0x81baa184b860b16084ba81bab475b075a1b3b1535480b860b560b160745084baa3b874b5b475b375b07581735471b860b560865074507120b0758073875360527532703250323120
private theorem box30493_10_gram56_checked : box30493_10_gram56.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram55_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram56_run (by decide +kernel)

private def box30493_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram55_right.bind (run row30493Orientation.signs 32 0x51a8a5b7a7b6a184a7547453a681a5818451a6b0a6805480b560745084ba81baa0b8b4a84385a085b475b075a584a184a0845061a0415480b860b560b16081608650845084ba5497b475b075a1849783817380738753745361534392607275627632547150616351743142314031b860b560865074507120312084ba5497b475b075978380738753745361532153439260727562635298327632953270325032423140313120))).map Grid.toRows)
private def box30493_10_gram57_run0 : Option (Grid 12) := box30493_10_gram57_run0Rows.map Grid.ofRows
private theorem box30493_10_gram57_run0_eq : (box30493_10_gram55_right.bind (run row30493Orientation.signs 32 0x51a8a5b7a7b6a184a7547453a681a5818451a6b0a6805480b560745084ba81baa0b8b4a84385a085b475b075a584a184a0845061a0415480b860b560b16081608650845084ba5497b475b075a1849783817380738753745361534392607275627632547150616351743142314031b860b560865074507120312084ba5497b475b075978380738753745361532153439260727562635298327632953270325032423140313120)) = box30493_10_gram57_run0 := by decide +kernel

private def box30493_10_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram57_run0.bind (run row30493Orientation.signs 32 0x51a8a5b7a7b6a184a7547453a681a5818451a6b0a6805480b560745084ba81baa0b8b4a84385a085b475b075a584a184a0845061a0415480b860b560b16081608650845084ba5497b475b075a184978381738073875374536153439260727562763254715061))).map Grid.toRows)
private def box30493_10_gram57_run32 : Option (Grid 12) := box30493_10_gram57_run32Rows.map Grid.ofRows
private theorem box30493_10_gram57_run32_eq : (box30493_10_gram57_run0.bind (run row30493Orientation.signs 32 0x51a8a5b7a7b6a184a7547453a681a5818451a6b0a6805480b560745084ba81baa0b8b4a84385a085b475b075a584a184a0845061a0415480b860b560b16081608650845084ba5497b475b075a184978381738073875374536153439260727562763254715061)) = box30493_10_gram57_run32 := by decide +kernel

private def box30493_10_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram57_run32.bind (run row30493Orientation.signs 19 0x51a8a5b7a7b6a184a7547453a681a5818451a6b0a6805480b560745084ba81baa0b8b4a84385))).map Grid.toRows)
private def box30493_10_gram57_run64 : Option (Grid 12) := box30493_10_gram57_run64Rows.map Grid.ofRows
private theorem box30493_10_gram57_run64_eq : (box30493_10_gram57_run32.bind (run row30493Orientation.signs 19 0x51a8a5b7a7b6a184a7547453a681a5818451a6b0a6805480b560745084ba81baa0b8b4a84385)) = box30493_10_gram57_run64 := by decide +kernel

private theorem box30493_10_gram57_run : box30493_10_gram55_right.bind (run row30493Orientation.signs 83 0x51a8a5b7a7b6a184a7547453a681a5818451a6b0a6805480b560745084ba81baa0b8b4a84385a085b475b075a584a184a0845061a0415480b860b560b16081608650845084ba5497b475b075a1849783817380738753745361534392607275627632547150616351743142314031b860b560865074507120312084ba5497b475b075978380738753745361532153439260727562635298327632953270325032423140313120) = box30493_10_gram57_run64 :=
  run_from_eq row30493Orientation.signs 32 51 0x51a8a5b7a7b6a184a7547453a681a5818451a6b0a6805480b560745084ba81baa0b8b4a84385a085b475b075a584a184a0845061a0415480b860b560b16081608650845084ba5497b475b075a1849783817380738753745361534392607275627632547150616351743142314031b860b560865074507120312084ba5497b475b075978380738753745361532153439260727562635298327632953270325032423140313120 box30493_10_gram57_run0_eq (run_from_eq row30493Orientation.signs 32 19 0x51a8a5b7a7b6a184a7547453a681a5818451a6b0a6805480b560745084ba81baa0b8b4a84385a085b475b075a584a184a0845061a0415480b860b560b16081608650845084ba5497b475b075a184978381738073875374536153439260727562763254715061 box30493_10_gram57_run32_eq (box30493_10_gram57_run64_eq))

def box30493_10_gram57 : Tree 12 := .close 83 0x51a8a5b7a7b6a184a7547453a681a5818451a6b0a6805480b560745084ba81baa0b8b4a84385a085b475b075a584a184a0845061a0415480b860b560b16081608650845084ba5497b475b075a1849783817380738753745361534392607275627632547150616351743142314031b860b560865074507120312084ba5497b475b075978380738753745361532153439260727562635298327632953270325032423140313120
private theorem box30493_10_gram57_checked : box30493_10_gram57.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram55_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram57_run (by decide +kernel)

def box30493_10_gram55 : Tree 12 := .split 18 0x745054977450549774505471b8608650b075978380739853875360727562763274536352 2 3 (88031437726760) box30493_10_gram56 box30493_10_gram57
private theorem box30493_10_gram55_checked : box30493_10_gram55.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram53_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram55_run box30493_10_gram55_left_eq box30493_10_gram55_right_eq box30493_10_gram56_checked box30493_10_gram57_checked

def box30493_10_gram53 : Tree 12 := .split 16 0x4031743064104392423140314392423171204310439287627032503242313120 3 5 (-110396012262934) box30493_10_gram54 box30493_10_gram55
private theorem box30493_10_gram53_checked : box30493_10_gram53.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram52_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram53_run box30493_10_gram53_left_eq box30493_10_gram53_right_eq box30493_10_gram54_checked box30493_10_gram55_checked

private def box30493_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram52_right.bind (run row30493Orientation.signs 32 0xb065b5a4a5845480845084bab4a85497b475b075749250614231b860b56086508450745084ba5497b475b0758073875374924392607275626152763254715061635197317431923142314031b860b5608650745074307120312043105496b07580738753915361532153439287627562635260527632953270325032423140313120))).map Grid.toRows)
private def box30493_10_gram58_run0 : Option (Grid 12) := box30493_10_gram58_run0Rows.map Grid.ofRows
private theorem box30493_10_gram58_run0_eq : (box30493_10_gram52_right.bind (run row30493Orientation.signs 32 0xb065b5a4a5845480845084bab4a85497b475b075749250614231b860b56086508450745084ba5497b475b0758073875374924392607275626152763254715061635197317431923142314031b860b5608650745074307120312043105496b07580738753915361532153439287627562635260527632953270325032423140313120)) = box30493_10_gram58_run0 := by decide +kernel

private def box30493_10_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram58_run0.bind (run row30493Orientation.signs 32 0xb065b5a4a5845480845084bab4a85497b475b075749250614231b860b56086508450745084ba5497b475b07580738753749243926072756261527632547150616351))).map Grid.toRows)
private def box30493_10_gram58_run32 : Option (Grid 12) := box30493_10_gram58_run32Rows.map Grid.ofRows
private theorem box30493_10_gram58_run32_eq : (box30493_10_gram58_run0.bind (run row30493Orientation.signs 32 0xb065b5a4a5845480845084bab4a85497b475b075749250614231b860b56086508450745084ba5497b475b07580738753749243926072756261527632547150616351)) = box30493_10_gram58_run32 := by decide +kernel

private def box30493_10_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram58_run32.bind (run row30493Orientation.signs 1 0xb065))).map Grid.toRows)
private def box30493_10_gram58_run64 : Option (Grid 12) := box30493_10_gram58_run64Rows.map Grid.ofRows
private theorem box30493_10_gram58_run64_eq : (box30493_10_gram58_run32.bind (run row30493Orientation.signs 1 0xb065)) = box30493_10_gram58_run64 := by decide +kernel

private theorem box30493_10_gram58_run : box30493_10_gram52_right.bind (run row30493Orientation.signs 65 0xb065b5a4a5845480845084bab4a85497b475b075749250614231b860b56086508450745084ba5497b475b0758073875374924392607275626152763254715061635197317431923142314031b860b5608650745074307120312043105496b07580738753915361532153439287627562635260527632953270325032423140313120) = box30493_10_gram58_run64 :=
  run_from_eq row30493Orientation.signs 32 33 0xb065b5a4a5845480845084bab4a85497b475b075749250614231b860b56086508450745084ba5497b475b0758073875374924392607275626152763254715061635197317431923142314031b860b5608650745074307120312043105496b07580738753915361532153439287627562635260527632953270325032423140313120 box30493_10_gram58_run0_eq (run_from_eq row30493Orientation.signs 32 1 0xb065b5a4a5845480845084bab4a85497b475b075749250614231b860b56086508450745084ba5497b475b07580738753749243926072756261527632547150616351 box30493_10_gram58_run32_eq (box30493_10_gram58_run64_eq))

def box30493_10_gram58 : Tree 12 := .close 65 0xb065b5a4a5845480845084bab4a85497b475b075749250614231b860b56086508450745084ba5497b475b0758073875374924392607275626152763254715061635197317431923142314031b860b5608650745074307120312043105496b07580738753915361532153439287627562635260527632953270325032423140313120
private theorem box30493_10_gram58_checked : box30493_10_gram58.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram52_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram58_run (by decide +kernel)

def box30493_10_gram52 : Tree 12 := .split 14 0x54966410605250616152403176503120865371532153635295325032 2 3 (92925723793107) box30493_10_gram53 box30493_10_gram58
private theorem box30493_10_gram52_checked : box30493_10_gram52.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram51_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram52_run box30493_10_gram52_left_eq box30493_10_gram52_right_eq box30493_10_gram53_checked box30493_10_gram58_checked

private theorem box30493_10_gram59_run : box30493_10_gram51_right.bind (run row30493Orientation.signs 0 0x0) = box30493_10_gram51_right :=
  run_from_zero row30493Orientation.signs 0 box30493_10_gram51_right

private def box30493_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram51_right 0 0 2 3 (92925723793107) false).map Grid.toRows)
private def box30493_10_gram59_left : Option (Grid 12) := box30493_10_gram59_leftRows.map Grid.ofRows
private theorem box30493_10_gram59_left_eq : splitChild? row30493Orientation.signs box30493_10_gram51_right 0 0 2 3 (92925723793107) false = box30493_10_gram59_left := by decide +kernel

private def box30493_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram51_right 0 0 2 3 (92925723793107) true).map Grid.toRows)
private def box30493_10_gram59_right : Option (Grid 12) := box30493_10_gram59_rightRows.map Grid.ofRows
private theorem box30493_10_gram59_right_eq : splitChild? row30493Orientation.signs box30493_10_gram51_right 0 0 2 3 (92925723793107) true = box30493_10_gram59_right := by decide +kernel

private def box30493_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram59_left.bind (run row30493Orientation.signs 1 0x8720))).map Grid.toRows)
private def box30493_10_gram60_run0 : Option (Grid 12) := box30493_10_gram60_run0Rows.map Grid.ofRows
private theorem box30493_10_gram60_run0_eq : (box30493_10_gram59_left.bind (run row30493Orientation.signs 1 0x8720)) = box30493_10_gram60_run0 := by decide +kernel

private theorem box30493_10_gram60_run : box30493_10_gram59_left.bind (run row30493Orientation.signs 1 0x8720) = box30493_10_gram60_run0 :=
  box30493_10_gram60_run0_eq

private def box30493_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram60_run0 0 0 3 5 (-98930639809776) false).map Grid.toRows)
private def box30493_10_gram60_left : Option (Grid 12) := box30493_10_gram60_leftRows.map Grid.ofRows
private theorem box30493_10_gram60_left_eq : splitChild? row30493Orientation.signs box30493_10_gram60_run0 0 0 3 5 (-98930639809776) false = box30493_10_gram60_left := by decide +kernel

private def box30493_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram60_run0 0 0 3 5 (-98930639809776) true).map Grid.toRows)
private def box30493_10_gram60_right : Option (Grid 12) := box30493_10_gram60_rightRows.map Grid.ofRows
private theorem box30493_10_gram60_right_eq : splitChild? row30493Orientation.signs box30493_10_gram60_run0 0 0 3 5 (-98930639809776) true = box30493_10_gram60_right := by decide +kernel

private def box30493_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram60_left.bind (run row30493Orientation.signs 3 0x431031202153))).map Grid.toRows)
private def box30493_10_gram61_run0 : Option (Grid 12) := box30493_10_gram61_run0Rows.map Grid.ofRows
private theorem box30493_10_gram61_run0_eq : (box30493_10_gram60_left.bind (run row30493Orientation.signs 3 0x431031202153)) = box30493_10_gram61_run0 := by decide +kernel

private theorem box30493_10_gram61_run : box30493_10_gram60_left.bind (run row30493Orientation.signs 3 0x431031202153) = box30493_10_gram61_run0 :=
  box30493_10_gram61_run0_eq

private def box30493_10_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram61_run0 0 0 2 3 (88031437726760) false).map Grid.toRows)
private def box30493_10_gram61_left : Option (Grid 12) := box30493_10_gram61_leftRows.map Grid.ofRows
private theorem box30493_10_gram61_left_eq : splitChild? row30493Orientation.signs box30493_10_gram61_run0 0 0 2 3 (88031437726760) false = box30493_10_gram61_left := by decide +kernel

private def box30493_10_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram61_run0 0 0 2 3 (88031437726760) true).map Grid.toRows)
private def box30493_10_gram61_right : Option (Grid 12) := box30493_10_gram61_rightRows.map Grid.ofRows
private theorem box30493_10_gram61_right_eq : splitChild? row30493Orientation.signs box30493_10_gram61_run0 0 0 2 3 (88031437726760) true = box30493_10_gram61_right := by decide +kernel

private def box30493_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram61_left.bind (run row30493Orientation.signs 32 0x821081baa185b1a4a5b3a1b38173b860b560b160b450a3b8b375b07554714031b860b5608160615071205497b075749397838073956387538653745343926352605298327532703250324231))).map Grid.toRows)
private def box30493_10_gram62_run0 : Option (Grid 12) := box30493_10_gram62_run0Rows.map Grid.ofRows
private theorem box30493_10_gram62_run0_eq : (box30493_10_gram61_left.bind (run row30493Orientation.signs 32 0x821081baa185b1a4a5b3a1b38173b860b560b160b450a3b8b375b07554714031b860b5608160615071205497b075749397838073956387538653745343926352605298327532703250324231)) = box30493_10_gram62_run0 := by decide +kernel

private def box30493_10_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram62_run0.bind (run row30493Orientation.signs 6 0x821081baa185b1a4a5b3a1b3))).map Grid.toRows)
private def box30493_10_gram62_run32 : Option (Grid 12) := box30493_10_gram62_run32Rows.map Grid.ofRows
private theorem box30493_10_gram62_run32_eq : (box30493_10_gram62_run0.bind (run row30493Orientation.signs 6 0x821081baa185b1a4a5b3a1b3)) = box30493_10_gram62_run32 := by decide +kernel

private theorem box30493_10_gram62_run : box30493_10_gram61_left.bind (run row30493Orientation.signs 38 0x821081baa185b1a4a5b3a1b38173b860b560b160b450a3b8b375b07554714031b860b5608160615071205497b075749397838073956387538653745343926352605298327532703250324231) = box30493_10_gram62_run32 :=
  run_from_eq row30493Orientation.signs 32 6 0x821081baa185b1a4a5b3a1b38173b860b560b160b450a3b8b375b07554714031b860b5608160615071205497b075749397838073956387538653745343926352605298327532703250324231 box30493_10_gram62_run0_eq (box30493_10_gram62_run32_eq)

def box30493_10_gram62 : Tree 12 := .close 38 0x821081baa185b1a4a5b3a1b38173b860b560b160b450a3b8b375b07554714031b860b5608160615071205497b075749397838073956387538653745343926352605298327532703250324231
private theorem box30493_10_gram62_checked : box30493_10_gram62.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram61_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram62_run (by decide +kernel)

private def box30493_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram61_right.bind (run row30493Orientation.signs 32 0x50bab0a8a581a041b56081baa0b8a185b075a5b3a0834031b860b560b160a3b8b1a8b375b07581734392607276324231b860b5608160865076507120b07580738753865361532153635260527532703250323120))).map Grid.toRows)
private def box30493_10_gram63_run0 : Option (Grid 12) := box30493_10_gram63_run0Rows.map Grid.ofRows
private theorem box30493_10_gram63_run0_eq : (box30493_10_gram61_right.bind (run row30493Orientation.signs 32 0x50bab0a8a581a041b56081baa0b8a185b075a5b3a0834031b860b560b160a3b8b1a8b375b07581734392607276324231b860b5608160865076507120b07580738753865361532153635260527532703250323120)) = box30493_10_gram63_run0 := by decide +kernel

private def box30493_10_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram63_run0.bind (run row30493Orientation.signs 10 0x50bab0a8a581a041b56081baa0b8a185b075a5b3))).map Grid.toRows)
private def box30493_10_gram63_run32 : Option (Grid 12) := box30493_10_gram63_run32Rows.map Grid.ofRows
private theorem box30493_10_gram63_run32_eq : (box30493_10_gram63_run0.bind (run row30493Orientation.signs 10 0x50bab0a8a581a041b56081baa0b8a185b075a5b3)) = box30493_10_gram63_run32 := by decide +kernel

private theorem box30493_10_gram63_run : box30493_10_gram61_right.bind (run row30493Orientation.signs 42 0x50bab0a8a581a041b56081baa0b8a185b075a5b3a0834031b860b560b160a3b8b1a8b375b07581734392607276324231b860b5608160865076507120b07580738753865361532153635260527532703250323120) = box30493_10_gram63_run32 :=
  run_from_eq row30493Orientation.signs 32 10 0x50bab0a8a581a041b56081baa0b8a185b075a5b3a0834031b860b560b160a3b8b1a8b375b07581734392607276324231b860b5608160865076507120b07580738753865361532153635260527532703250323120 box30493_10_gram63_run0_eq (box30493_10_gram63_run32_eq)

def box30493_10_gram63 : Tree 12 := .close 42 0x50bab0a8a581a041b56081baa0b8a185b075a5b3a0834031b860b560b160a3b8b1a8b375b07581734392607276324231b860b5608160865076507120b07580738753865361532153635260527532703250323120
private theorem box30493_10_gram63_checked : box30493_10_gram63.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram61_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram63_run (by decide +kernel)

def box30493_10_gram61 : Tree 12 := .split 3 0x431031202153 2 3 (88031437726760) box30493_10_gram62 box30493_10_gram63
private theorem box30493_10_gram61_checked : box30493_10_gram61.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram60_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram61_run box30493_10_gram61_left_eq box30493_10_gram61_right_eq box30493_10_gram62_checked box30493_10_gram63_checked

private theorem box30493_10_gram64_run : box30493_10_gram60_right.bind (run row30493Orientation.signs 0 0x0) = box30493_10_gram60_right :=
  run_from_zero row30493Orientation.signs 0 box30493_10_gram60_right

private def box30493_10_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram60_right 0 0 2 3 (88031437726760) false).map Grid.toRows)
private def box30493_10_gram64_left : Option (Grid 12) := box30493_10_gram64_leftRows.map Grid.ofRows
private theorem box30493_10_gram64_left_eq : splitChild? row30493Orientation.signs box30493_10_gram60_right 0 0 2 3 (88031437726760) false = box30493_10_gram64_left := by decide +kernel

private def box30493_10_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram60_right 0 0 2 3 (88031437726760) true).map Grid.toRows)
private def box30493_10_gram64_right : Option (Grid 12) := box30493_10_gram64_rightRows.map Grid.ofRows
private theorem box30493_10_gram64_right_eq : splitChild? row30493Orientation.signs box30493_10_gram60_right 0 0 2 3 (88031437726760) true = box30493_10_gram64_right := by decide +kernel

private def box30493_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram64_left.bind (run row30493Orientation.signs 32 0x821081baa185b175b1a4a5b3b431b560a3b8b1a8a185b375b175b075a5b38173439243824231b860b560712031204210a3b89286b375b07598534031b860b560816021503120b07580739563875386538253215363526052753270325032))).map Grid.toRows)
private def box30493_10_gram65_run0 : Option (Grid 12) := box30493_10_gram65_run0Rows.map Grid.ofRows
private theorem box30493_10_gram65_run0_eq : (box30493_10_gram64_left.bind (run row30493Orientation.signs 32 0x821081baa185b175b1a4a5b3b431b560a3b8b1a8a185b375b175b075a5b38173439243824231b860b560712031204210a3b89286b375b07598534031b860b560816021503120b07580739563875386538253215363526052753270325032)) = box30493_10_gram65_run0 := by decide +kernel

private def box30493_10_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram65_run0.bind (run row30493Orientation.signs 15 0x821081baa185b175b1a4a5b3b431b560a3b8b1a8a185b375b175b075a5b3))).map Grid.toRows)
private def box30493_10_gram65_run32 : Option (Grid 12) := box30493_10_gram65_run32Rows.map Grid.ofRows
private theorem box30493_10_gram65_run32_eq : (box30493_10_gram65_run0.bind (run row30493Orientation.signs 15 0x821081baa185b175b1a4a5b3b431b560a3b8b1a8a185b375b175b075a5b3)) = box30493_10_gram65_run32 := by decide +kernel

private theorem box30493_10_gram65_run : box30493_10_gram64_left.bind (run row30493Orientation.signs 47 0x821081baa185b175b1a4a5b3b431b560a3b8b1a8a185b375b175b075a5b38173439243824231b860b560712031204210a3b89286b375b07598534031b860b560816021503120b07580739563875386538253215363526052753270325032) = box30493_10_gram65_run32 :=
  run_from_eq row30493Orientation.signs 32 15 0x821081baa185b175b1a4a5b3b431b560a3b8b1a8a185b375b175b075a5b38173439243824231b860b560712031204210a3b89286b375b07598534031b860b560816021503120b07580739563875386538253215363526052753270325032 box30493_10_gram65_run0_eq (box30493_10_gram65_run32_eq)

def box30493_10_gram65 : Tree 12 := .close 47 0x821081baa185b175b1a4a5b3b431b560a3b8b1a8a185b375b175b075a5b38173439243824231b860b560712031204210a3b89286b375b07598534031b860b560816021503120b07580739563875386538253215363526052753270325032
private theorem box30493_10_gram65_checked : box30493_10_gram65.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram64_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram65_run (by decide +kernel)

private def box30493_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram64_right.bind (run row30493Orientation.signs 27 0x81bab1a8a185b175a5b38173b860b560816071203120a3b8b375b075b860b5602150b075807387538653215363526052753270325032))).map Grid.toRows)
private def box30493_10_gram66_run0 : Option (Grid 12) := box30493_10_gram66_run0Rows.map Grid.ofRows
private theorem box30493_10_gram66_run0_eq : (box30493_10_gram64_right.bind (run row30493Orientation.signs 27 0x81bab1a8a185b175a5b38173b860b560816071203120a3b8b375b075b860b5602150b075807387538653215363526052753270325032)) = box30493_10_gram66_run0 := by decide +kernel

private theorem box30493_10_gram66_run : box30493_10_gram64_right.bind (run row30493Orientation.signs 27 0x81bab1a8a185b175a5b38173b860b560816071203120a3b8b375b075b860b5602150b075807387538653215363526052753270325032) = box30493_10_gram66_run0 :=
  box30493_10_gram66_run0_eq

def box30493_10_gram66 : Tree 12 := .close 27 0x81bab1a8a185b175a5b38173b860b560816071203120a3b8b375b075b860b5602150b075807387538653215363526052753270325032
private theorem box30493_10_gram66_checked : box30493_10_gram66.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram64_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram66_run (by decide +kernel)

def box30493_10_gram64 : Tree 12 := .split 0 0x0 2 3 (88031437726760) box30493_10_gram65 box30493_10_gram66
private theorem box30493_10_gram64_checked : box30493_10_gram64.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram60_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram64_run box30493_10_gram64_left_eq box30493_10_gram64_right_eq box30493_10_gram65_checked box30493_10_gram66_checked

def box30493_10_gram60 : Tree 12 := .split 1 0x8720 3 5 (-98930639809776) box30493_10_gram61 box30493_10_gram64
private theorem box30493_10_gram60_checked : box30493_10_gram60.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram59_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram60_run box30493_10_gram60_left_eq box30493_10_gram60_right_eq box30493_10_gram61_checked box30493_10_gram64_checked

private def box30493_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram59_right.bind (run row30493Orientation.signs 19 0x6410403143924231439260727562615276324231765087207120312021536352983270325032))).map Grid.toRows)
private def box30493_10_gram67_run0 : Option (Grid 12) := box30493_10_gram67_run0Rows.map Grid.ofRows
private theorem box30493_10_gram67_run0_eq : (box30493_10_gram59_right.bind (run row30493Orientation.signs 19 0x6410403143924231439260727562615276324231765087207120312021536352983270325032)) = box30493_10_gram67_run0 := by decide +kernel

private theorem box30493_10_gram67_run : box30493_10_gram59_right.bind (run row30493Orientation.signs 19 0x6410403143924231439260727562615276324231765087207120312021536352983270325032) = box30493_10_gram67_run0 :=
  box30493_10_gram67_run0_eq

private def box30493_10_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram67_run0 0 0 3 5 (-98930639809776) false).map Grid.toRows)
private def box30493_10_gram67_left : Option (Grid 12) := box30493_10_gram67_leftRows.map Grid.ofRows
private theorem box30493_10_gram67_left_eq : splitChild? row30493Orientation.signs box30493_10_gram67_run0 0 0 3 5 (-98930639809776) false = box30493_10_gram67_left := by decide +kernel

private def box30493_10_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram67_run0 0 0 3 5 (-98930639809776) true).map Grid.toRows)
private def box30493_10_gram67_right : Option (Grid 12) := box30493_10_gram67_rightRows.map Grid.ofRows
private theorem box30493_10_gram67_right_eq : splitChild? row30493Orientation.signs box30493_10_gram67_run0 0 0 3 5 (-98930639809776) true = box30493_10_gram67_right := by decide +kernel

private def box30493_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram67_left.bind (run row30493Orientation.signs 32 0x81baa1b8b8a0b860b160b0a8b061a041b8604085b075b1a4a1845480b560b45084ba5497b475b075745343925471506142314031b860b560b1608650745074304310b0759783807387537453815361534392607275627632506142314031816031205496715361532153635295325032))).map Grid.toRows)
private def box30493_10_gram68_run0 : Option (Grid 12) := box30493_10_gram68_run0Rows.map Grid.ofRows
private theorem box30493_10_gram68_run0_eq : (box30493_10_gram67_left.bind (run row30493Orientation.signs 32 0x81baa1b8b8a0b860b160b0a8b061a041b8604085b075b1a4a1845480b560b45084ba5497b475b075745343925471506142314031b860b560b1608650745074304310b0759783807387537453815361534392607275627632506142314031816031205496715361532153635295325032)) = box30493_10_gram68_run0 := by decide +kernel

private def box30493_10_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram68_run0.bind (run row30493Orientation.signs 24 0x81baa1b8b8a0b860b160b0a8b061a041b8604085b075b1a4a1845480b560b45084ba5497b475b0757453439254715061))).map Grid.toRows)
private def box30493_10_gram68_run32 : Option (Grid 12) := box30493_10_gram68_run32Rows.map Grid.ofRows
private theorem box30493_10_gram68_run32_eq : (box30493_10_gram68_run0.bind (run row30493Orientation.signs 24 0x81baa1b8b8a0b860b160b0a8b061a041b8604085b075b1a4a1845480b560b45084ba5497b475b0757453439254715061)) = box30493_10_gram68_run32 := by decide +kernel

private theorem box30493_10_gram68_run : box30493_10_gram67_left.bind (run row30493Orientation.signs 56 0x81baa1b8b8a0b860b160b0a8b061a041b8604085b075b1a4a1845480b560b45084ba5497b475b075745343925471506142314031b860b560b1608650745074304310b0759783807387537453815361534392607275627632506142314031816031205496715361532153635295325032) = box30493_10_gram68_run32 :=
  run_from_eq row30493Orientation.signs 32 24 0x81baa1b8b8a0b860b160b0a8b061a041b8604085b075b1a4a1845480b560b45084ba5497b475b075745343925471506142314031b860b560b1608650745074304310b0759783807387537453815361534392607275627632506142314031816031205496715361532153635295325032 box30493_10_gram68_run0_eq (box30493_10_gram68_run32_eq)

def box30493_10_gram68 : Tree 12 := .close 56 0x81baa1b8b8a0b860b160b0a8b061a041b8604085b075b1a4a1845480b560b45084ba5497b475b075745343925471506142314031b860b560b1608650745074304310b0759783807387537453815361534392607275627632506142314031816031205496715361532153635295325032
private theorem box30493_10_gram68_checked : box30493_10_gram68.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram67_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram68_run (by decide +kernel)

private def box30493_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram67_right.bind (run row30493Orientation.signs 2 0x50616352))).map Grid.toRows)
private def box30493_10_gram69_run0 : Option (Grid 12) := box30493_10_gram69_run0Rows.map Grid.ofRows
private theorem box30493_10_gram69_run0_eq : (box30493_10_gram67_right.bind (run row30493Orientation.signs 2 0x50616352)) = box30493_10_gram69_run0 := by decide +kernel

private theorem box30493_10_gram69_run : box30493_10_gram67_right.bind (run row30493Orientation.signs 2 0x50616352) = box30493_10_gram69_run0 :=
  box30493_10_gram69_run0_eq

private def box30493_10_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram69_run0 0 0 2 3 (97820009859454) false).map Grid.toRows)
private def box30493_10_gram69_left : Option (Grid 12) := box30493_10_gram69_leftRows.map Grid.ofRows
private theorem box30493_10_gram69_left_eq : splitChild? row30493Orientation.signs box30493_10_gram69_run0 0 0 2 3 (97820009859454) false = box30493_10_gram69_left := by decide +kernel

private def box30493_10_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram69_run0 0 0 2 3 (97820009859454) true).map Grid.toRows)
private def box30493_10_gram69_right : Option (Grid 12) := box30493_10_gram69_rightRows.map Grid.ofRows
private theorem box30493_10_gram69_right_eq : splitChild? row30493Orientation.signs box30493_10_gram69_run0 0 0 2 3 (97820009859454) true = box30493_10_gram69_right := by decide +kernel

private def box30493_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram69_left.bind (run row30493Orientation.signs 28 0x821081baa185a5b3b860b560b160a3b8b1a8b375b07560727632b860b56081608650b0758173807387538653615363526052753270325032))).map Grid.toRows)
private def box30493_10_gram70_run0 : Option (Grid 12) := box30493_10_gram70_run0Rows.map Grid.ofRows
private theorem box30493_10_gram70_run0_eq : (box30493_10_gram69_left.bind (run row30493Orientation.signs 28 0x821081baa185a5b3b860b560b160a3b8b1a8b375b07560727632b860b56081608650b0758173807387538653615363526052753270325032)) = box30493_10_gram70_run0 := by decide +kernel

private theorem box30493_10_gram70_run : box30493_10_gram69_left.bind (run row30493Orientation.signs 28 0x821081baa185a5b3b860b560b160a3b8b1a8b375b07560727632b860b56081608650b0758173807387538653615363526052753270325032) = box30493_10_gram70_run0 :=
  box30493_10_gram70_run0_eq

def box30493_10_gram70 : Tree 12 := .close 28 0x821081baa185a5b3b860b560b160a3b8b1a8b375b07560727632b860b56081608650b0758173807387538653615363526052753270325032
private theorem box30493_10_gram70_checked : box30493_10_gram70.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram69_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram70_run (by decide +kernel)

private def box30493_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram69_right.bind (run row30493Orientation.signs 32 0x821081baa185b1a4a5b3a1b3b860b560b16081608650b450a3b85497b375b0759783607275627632b860b5608650b07581738073875361536072635276329532753270325032))).map Grid.toRows)
private def box30493_10_gram71_run0 : Option (Grid 12) := box30493_10_gram71_run0Rows.map Grid.ofRows
private theorem box30493_10_gram71_run0_eq : (box30493_10_gram69_right.bind (run row30493Orientation.signs 32 0x821081baa185b1a4a5b3a1b3b860b560b16081608650b450a3b85497b375b0759783607275627632b860b5608650b07581738073875361536072635276329532753270325032)) = box30493_10_gram71_run0 := by decide +kernel

private def box30493_10_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram71_run0.bind (run row30493Orientation.signs 3 0x821081baa185))).map Grid.toRows)
private def box30493_10_gram71_run32 : Option (Grid 12) := box30493_10_gram71_run32Rows.map Grid.ofRows
private theorem box30493_10_gram71_run32_eq : (box30493_10_gram71_run0.bind (run row30493Orientation.signs 3 0x821081baa185)) = box30493_10_gram71_run32 := by decide +kernel

private theorem box30493_10_gram71_run : box30493_10_gram69_right.bind (run row30493Orientation.signs 35 0x821081baa185b1a4a5b3a1b3b860b560b16081608650b450a3b85497b375b0759783607275627632b860b5608650b07581738073875361536072635276329532753270325032) = box30493_10_gram71_run32 :=
  run_from_eq row30493Orientation.signs 32 3 0x821081baa185b1a4a5b3a1b3b860b560b16081608650b450a3b85497b375b0759783607275627632b860b5608650b07581738073875361536072635276329532753270325032 box30493_10_gram71_run0_eq (box30493_10_gram71_run32_eq)

def box30493_10_gram71 : Tree 12 := .close 35 0x821081baa185b1a4a5b3a1b3b860b560b16081608650b450a3b85497b375b0759783607275627632b860b5608650b07581738073875361536072635276329532753270325032
private theorem box30493_10_gram71_checked : box30493_10_gram71.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram69_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram71_run (by decide +kernel)

def box30493_10_gram69 : Tree 12 := .split 2 0x50616352 2 3 (97820009859454) box30493_10_gram70 box30493_10_gram71
private theorem box30493_10_gram69_checked : box30493_10_gram69.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram67_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram69_run box30493_10_gram69_left_eq box30493_10_gram69_right_eq box30493_10_gram70_checked box30493_10_gram71_checked

def box30493_10_gram67 : Tree 12 := .split 19 0x6410403143924231439260727562615276324231765087207120312021536352983270325032 3 5 (-98930639809776) box30493_10_gram68 box30493_10_gram69
private theorem box30493_10_gram67_checked : box30493_10_gram67.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram59_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram67_run box30493_10_gram67_left_eq box30493_10_gram67_right_eq box30493_10_gram68_checked box30493_10_gram69_checked

def box30493_10_gram59 : Tree 12 := .split 0 0x0 2 3 (92925723793107) box30493_10_gram60 box30493_10_gram67
private theorem box30493_10_gram59_checked : box30493_10_gram59.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram51_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram59_run box30493_10_gram59_left_eq box30493_10_gram59_right_eq box30493_10_gram60_checked box30493_10_gram67_checked

def box30493_10_gram51 : Tree 12 := .split 1 0x7032 3 5 (-104663326036355) box30493_10_gram52 box30493_10_gram59
theorem box30493_10_gram51_checked : box30493_10_gram51.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram51_run box30493_10_gram51_left_eq box30493_10_gram51_right_eq box30493_10_gram52_checked box30493_10_gram59_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
