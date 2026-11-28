module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.Bounds

/-! # Gram checks for row 30493 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram19_right.bind (run row30493Orientation.signs 3 0x215398327032))).map Grid.toRows)
private def box30493_11_gram51_run0 : Option (Grid 12) := box30493_11_gram51_run0Rows.map Grid.ofRows
private theorem box30493_11_gram51_run0_eq : (box30493_11_gram19_right.bind (run row30493Orientation.signs 3 0x215398327032)) = box30493_11_gram51_run0 := by decide +kernel

private theorem box30493_11_gram51_run : box30493_11_gram19_right.bind (run row30493Orientation.signs 3 0x215398327032) = box30493_11_gram51_run0 :=
  box30493_11_gram51_run0_eq

private def box30493_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram51_run0 0 0 3 5 (-105438220737365) false).map Grid.toRows)
private def box30493_11_gram51_left : Option (Grid 12) := box30493_11_gram51_leftRows.map Grid.ofRows
private theorem box30493_11_gram51_left_eq : splitChild? row30493Orientation.signs box30493_11_gram51_run0 0 0 3 5 (-105438220737365) false = box30493_11_gram51_left := by decide +kernel

private def box30493_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram51_run0 0 0 3 5 (-105438220737365) true).map Grid.toRows)
private def box30493_11_gram51_right : Option (Grid 12) := box30493_11_gram51_rightRows.map Grid.ofRows
private theorem box30493_11_gram51_right_eq : splitChild? row30493Orientation.signs box30493_11_gram51_run0 0 0 3 5 (-105438220737365) true = box30493_11_gram51_right := by decide +kernel

private def box30493_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram51_left.bind (run row30493Orientation.signs 10 0x5061876261527650549386532153635295325032))).map Grid.toRows)
private def box30493_11_gram52_run0 : Option (Grid 12) := box30493_11_gram52_run0Rows.map Grid.ofRows
private theorem box30493_11_gram52_run0_eq : (box30493_11_gram51_left.bind (run row30493Orientation.signs 10 0x5061876261527650549386532153635295325032)) = box30493_11_gram52_run0 := by decide +kernel

private theorem box30493_11_gram52_run : box30493_11_gram51_left.bind (run row30493Orientation.signs 10 0x5061876261527650549386532153635295325032) = box30493_11_gram52_run0 :=
  box30493_11_gram52_run0_eq

private def box30493_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram52_run0 0 0 2 3 (92910059407307) false).map Grid.toRows)
private def box30493_11_gram52_left : Option (Grid 12) := box30493_11_gram52_leftRows.map Grid.ofRows
private theorem box30493_11_gram52_left_eq : splitChild? row30493Orientation.signs box30493_11_gram52_run0 0 0 2 3 (92910059407307) false = box30493_11_gram52_left := by decide +kernel

private def box30493_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram52_run0 0 0 2 3 (92910059407307) true).map Grid.toRows)
private def box30493_11_gram52_right : Option (Grid 12) := box30493_11_gram52_rightRows.map Grid.ofRows
private theorem box30493_11_gram52_right_eq : splitChild? row30493Orientation.signs box30493_11_gram52_run0 0 0 2 3 (92910059407307) true = box30493_11_gram52_right := by decide +kernel

private def box30493_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram52_left.bind (run row30493Orientation.signs 23 0x40317450549743924231745043927562763254714231403174307120431074534392703250326351423140313120))).map Grid.toRows)
private def box30493_11_gram53_run0 : Option (Grid 12) := box30493_11_gram53_run0Rows.map Grid.ofRows
private theorem box30493_11_gram53_run0_eq : (box30493_11_gram52_left.bind (run row30493Orientation.signs 23 0x40317450549743924231745043927562763254714231403174307120431074534392703250326351423140313120)) = box30493_11_gram53_run0 := by decide +kernel

private theorem box30493_11_gram53_run : box30493_11_gram52_left.bind (run row30493Orientation.signs 23 0x40317450549743924231745043927562763254714231403174307120431074534392703250326351423140313120) = box30493_11_gram53_run0 :=
  box30493_11_gram53_run0_eq

private def box30493_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram53_run0 0 0 3 5 (-111148381475384) false).map Grid.toRows)
private def box30493_11_gram53_left : Option (Grid 12) := box30493_11_gram53_leftRows.map Grid.ofRows
private theorem box30493_11_gram53_left_eq : splitChild? row30493Orientation.signs box30493_11_gram53_run0 0 0 3 5 (-111148381475384) false = box30493_11_gram53_left := by decide +kernel

private def box30493_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram53_run0 0 0 3 5 (-111148381475384) true).map Grid.toRows)
private def box30493_11_gram53_right : Option (Grid 12) := box30493_11_gram53_rightRows.map Grid.ofRows
private theorem box30493_11_gram53_right_eq : splitChild? row30493Orientation.signs box30493_11_gram53_run0 0 0 3 5 (-111148381475384) true = box30493_11_gram53_right := by decide +kernel

private def box30493_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram53_left.bind (run row30493Orientation.signs 32 0xa065a0845084a58340824281a361a06180618451a3418241a6b0423084ba81baa0b8b4a8b0a843854085b475b075b8a4a584a1848254a041743142315480b860b560b160b45084507450421084ba43854085b475b075a184807387536072756250615480b860b5608450745084ba5497b475b075768380738753865374538153439260727562615276325061635142314031b860b5608160745031205497b07597838073985387538653715361532153635260529532503263517531))).map Grid.toRows)
private def box30493_11_gram54_run0 : Option (Grid 12) := box30493_11_gram54_run0Rows.map Grid.ofRows
private theorem box30493_11_gram54_run0_eq : (box30493_11_gram53_left.bind (run row30493Orientation.signs 32 0xa065a0845084a58340824281a361a06180618451a3418241a6b0423084ba81baa0b8b4a8b0a843854085b475b075b8a4a584a1848254a041743142315480b860b560b160b45084507450421084ba43854085b475b075a184807387536072756250615480b860b5608450745084ba5497b475b075768380738753865374538153439260727562615276325061635142314031b860b5608160745031205497b07597838073985387538653715361532153635260529532503263517531)) = box30493_11_gram54_run0 := by decide +kernel

private def box30493_11_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram54_run0.bind (run row30493Orientation.signs 32 0xa065a0845084a58340824281a361a06180618451a3418241a6b0423084ba81baa0b8b4a8b0a843854085b475b075b8a4a584a1848254a041743142315480b860b560b160b45084507450421084ba43854085b475b075a184807387536072756250615480b860b5608450745084ba5497b475b0757683807387538653))).map Grid.toRows)
private def box30493_11_gram54_run32 : Option (Grid 12) := box30493_11_gram54_run32Rows.map Grid.ofRows
private theorem box30493_11_gram54_run32_eq : (box30493_11_gram54_run0.bind (run row30493Orientation.signs 32 0xa065a0845084a58340824281a361a06180618451a3418241a6b0423084ba81baa0b8b4a8b0a843854085b475b075b8a4a584a1848254a041743142315480b860b560b160b45084507450421084ba43854085b475b075a184807387536072756250615480b860b5608450745084ba5497b475b0757683807387538653)) = box30493_11_gram54_run32 := by decide +kernel

private def box30493_11_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram54_run32.bind (run row30493Orientation.signs 30 0xa065a0845084a58340824281a361a06180618451a3418241a6b0423084ba81baa0b8b4a8b0a843854085b475b075b8a4a584a1848254a04174314231))).map Grid.toRows)
private def box30493_11_gram54_run64 : Option (Grid 12) := box30493_11_gram54_run64Rows.map Grid.ofRows
private theorem box30493_11_gram54_run64_eq : (box30493_11_gram54_run32.bind (run row30493Orientation.signs 30 0xa065a0845084a58340824281a361a06180618451a3418241a6b0423084ba81baa0b8b4a8b0a843854085b475b075b8a4a584a1848254a04174314231)) = box30493_11_gram54_run64 := by decide +kernel

private theorem box30493_11_gram54_run : box30493_11_gram53_left.bind (run row30493Orientation.signs 94 0xa065a0845084a58340824281a361a06180618451a3418241a6b0423084ba81baa0b8b4a8b0a843854085b475b075b8a4a584a1848254a041743142315480b860b560b160b45084507450421084ba43854085b475b075a184807387536072756250615480b860b5608450745084ba5497b475b075768380738753865374538153439260727562615276325061635142314031b860b5608160745031205497b07597838073985387538653715361532153635260529532503263517531) = box30493_11_gram54_run64 :=
  run_from_eq row30493Orientation.signs 32 62 0xa065a0845084a58340824281a361a06180618451a3418241a6b0423084ba81baa0b8b4a8b0a843854085b475b075b8a4a584a1848254a041743142315480b860b560b160b45084507450421084ba43854085b475b075a184807387536072756250615480b860b5608450745084ba5497b475b075768380738753865374538153439260727562615276325061635142314031b860b5608160745031205497b07597838073985387538653715361532153635260529532503263517531 box30493_11_gram54_run0_eq (run_from_eq row30493Orientation.signs 32 30 0xa065a0845084a58340824281a361a06180618451a3418241a6b0423084ba81baa0b8b4a8b0a843854085b475b075b8a4a584a1848254a041743142315480b860b560b160b45084507450421084ba43854085b475b075a184807387536072756250615480b860b5608450745084ba5497b475b0757683807387538653 box30493_11_gram54_run32_eq (box30493_11_gram54_run64_eq))

def box30493_11_gram54 : Tree 12 := .close 94 0xa065a0845084a58340824281a361a06180618451a3418241a6b0423084ba81baa0b8b4a8b0a843854085b475b075b8a4a584a1848254a041743142315480b860b560b160b45084507450421084ba43854085b475b075a184807387536072756250615480b860b5608450745084ba5497b475b075768380738753865374538153439260727562615276325061635142314031b860b5608160745031205497b07597838073985387538653715361532153635260529532503263517531
private theorem box30493_11_gram54_checked : box30493_11_gram54.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram53_left = true :=
  Tree.checkToFrom_close_eq box30493_11_gram54_run (by decide +kernel)

private def box30493_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram53_right.bind (run row30493Orientation.signs 15 0x549774505497b860865074505497b0759783807387536072756276326352))).map Grid.toRows)
private def box30493_11_gram55_run0 : Option (Grid 12) := box30493_11_gram55_run0Rows.map Grid.ofRows
private theorem box30493_11_gram55_run0_eq : (box30493_11_gram53_right.bind (run row30493Orientation.signs 15 0x549774505497b860865074505497b0759783807387536072756276326352)) = box30493_11_gram55_run0 := by decide +kernel

private theorem box30493_11_gram55_run : box30493_11_gram53_right.bind (run row30493Orientation.signs 15 0x549774505497b860865074505497b0759783807387536072756276326352) = box30493_11_gram55_run0 :=
  box30493_11_gram55_run0_eq

private def box30493_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram55_run0 0 0 2 3 (88094767335720) false).map Grid.toRows)
private def box30493_11_gram55_left : Option (Grid 12) := box30493_11_gram55_leftRows.map Grid.ofRows
private theorem box30493_11_gram55_left_eq : splitChild? row30493Orientation.signs box30493_11_gram55_run0 0 0 2 3 (88094767335720) false = box30493_11_gram55_left := by decide +kernel

private def box30493_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram55_run0 0 0 2 3 (88094767335720) true).map Grid.toRows)
private def box30493_11_gram55_right : Option (Grid 12) := box30493_11_gram55_rightRows.map Grid.ofRows
private theorem box30493_11_gram55_right_eq : splitChild? row30493Orientation.signs box30493_11_gram55_run0 0 0 2 3 (88094767335720) true = box30493_11_gram55_right := by decide +kernel

private def box30493_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram55_left.bind (run row30493Orientation.signs 32 0x821081baa184b8a0b860b16084ba81bab475b075a18474534382a04154804280b860b560b16086507450421084bab475b075a18481737453439260727632547142314031b860b56086507450712084ba5497b475b075978380739853875374538253439263526052753270325032423140313120))).map Grid.toRows)
private def box30493_11_gram56_run0 : Option (Grid 12) := box30493_11_gram56_run0Rows.map Grid.ofRows
private theorem box30493_11_gram56_run0_eq : (box30493_11_gram55_left.bind (run row30493Orientation.signs 32 0x821081baa184b8a0b860b16084ba81bab475b075a18474534382a04154804280b860b560b16086507450421084bab475b075a18481737453439260727632547142314031b860b56086507450712084ba5497b475b075978380739853875374538253439263526052753270325032423140313120)) = box30493_11_gram56_run0 := by decide +kernel

private def box30493_11_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram56_run0.bind (run row30493Orientation.signs 26 0x821081baa184b8a0b860b16084ba81bab475b075a18474534382a04154804280b860b560b16086507450421084bab475b075a184))).map Grid.toRows)
private def box30493_11_gram56_run32 : Option (Grid 12) := box30493_11_gram56_run32Rows.map Grid.ofRows
private theorem box30493_11_gram56_run32_eq : (box30493_11_gram56_run0.bind (run row30493Orientation.signs 26 0x821081baa184b8a0b860b16084ba81bab475b075a18474534382a04154804280b860b560b16086507450421084bab475b075a184)) = box30493_11_gram56_run32 := by decide +kernel

private theorem box30493_11_gram56_run : box30493_11_gram55_left.bind (run row30493Orientation.signs 58 0x821081baa184b8a0b860b16084ba81bab475b075a18474534382a04154804280b860b560b16086507450421084bab475b075a18481737453439260727632547142314031b860b56086507450712084ba5497b475b075978380739853875374538253439263526052753270325032423140313120) = box30493_11_gram56_run32 :=
  run_from_eq row30493Orientation.signs 32 26 0x821081baa184b8a0b860b16084ba81bab475b075a18474534382a04154804280b860b560b16086507450421084bab475b075a18481737453439260727632547142314031b860b56086507450712084ba5497b475b075978380739853875374538253439263526052753270325032423140313120 box30493_11_gram56_run0_eq (box30493_11_gram56_run32_eq)

def box30493_11_gram56 : Tree 12 := .close 58 0x821081baa184b8a0b860b16084ba81bab475b075a18474534382a04154804280b860b560b16086507450421084bab475b075a18481737453439260727632547142314031b860b56086507450712084ba5497b475b075978380739853875374538253439263526052753270325032423140313120
private theorem box30493_11_gram56_checked : box30493_11_gram56.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram55_left = true :=
  Tree.checkToFrom_close_eq box30493_11_gram56_run (by decide +kernel)

private def box30493_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram55_right.bind (run row30493Orientation.signs 32 0x821081baa184b860b1608650845084bab475b0758173807387537453439260727562763254715061743142314031b860b5608650745071203120b0758073615321534392607275626352763270325032))).map Grid.toRows)
private def box30493_11_gram57_run0 : Option (Grid 12) := box30493_11_gram57_run0Rows.map Grid.ofRows
private theorem box30493_11_gram57_run0_eq : (box30493_11_gram55_right.bind (run row30493Orientation.signs 32 0x821081baa184b860b1608650845084bab475b0758173807387537453439260727562763254715061743142314031b860b5608650745071203120b0758073615321534392607275626352763270325032)) = box30493_11_gram57_run0 := by decide +kernel

private def box30493_11_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram57_run0.bind (run row30493Orientation.signs 8 0x821081baa184b860b1608650845084ba))).map Grid.toRows)
private def box30493_11_gram57_run32 : Option (Grid 12) := box30493_11_gram57_run32Rows.map Grid.ofRows
private theorem box30493_11_gram57_run32_eq : (box30493_11_gram57_run0.bind (run row30493Orientation.signs 8 0x821081baa184b860b1608650845084ba)) = box30493_11_gram57_run32 := by decide +kernel

private theorem box30493_11_gram57_run : box30493_11_gram55_right.bind (run row30493Orientation.signs 40 0x821081baa184b860b1608650845084bab475b0758173807387537453439260727562763254715061743142314031b860b5608650745071203120b0758073615321534392607275626352763270325032) = box30493_11_gram57_run32 :=
  run_from_eq row30493Orientation.signs 32 8 0x821081baa184b860b1608650845084bab475b0758173807387537453439260727562763254715061743142314031b860b5608650745071203120b0758073615321534392607275626352763270325032 box30493_11_gram57_run0_eq (box30493_11_gram57_run32_eq)

def box30493_11_gram57 : Tree 12 := .close 40 0x821081baa184b860b1608650845084bab475b0758173807387537453439260727562763254715061743142314031b860b5608650745071203120b0758073615321534392607275626352763270325032
private theorem box30493_11_gram57_checked : box30493_11_gram57.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram55_right = true :=
  Tree.checkToFrom_close_eq box30493_11_gram57_run (by decide +kernel)

def box30493_11_gram55 : Tree 12 := .split 15 0x549774505497b860865074505497b0759783807387536072756276326352 2 3 (88094767335720) box30493_11_gram56 box30493_11_gram57
private theorem box30493_11_gram55_checked : box30493_11_gram55.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram53_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram55_run box30493_11_gram55_left_eq box30493_11_gram55_right_eq box30493_11_gram56_checked box30493_11_gram57_checked

def box30493_11_gram53 : Tree 12 := .split 23 0x40317450549743924231745043927562763254714231403174307120431074534392703250326351423140313120 3 5 (-111148381475384) box30493_11_gram54 box30493_11_gram55
private theorem box30493_11_gram53_checked : box30493_11_gram53.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram52_left = true :=
  Tree.checkToFrom_split_eq box30493_11_gram53_run box30493_11_gram53_left_eq box30493_11_gram53_right_eq box30493_11_gram54_checked box30493_11_gram55_checked

private def box30493_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram52_right.bind (run row30493Orientation.signs 32 0x81baa1b8b8a4b1a4a184b860b16081608650b450845084ba5497b596b975b475b0759574817380738753715374926072756261527632547150616351973175317431923142314031b860b560745074307120312043109185b07554938163806398538653615321534392756263526052763295327032503263519531423140313120))).map Grid.toRows)
private def box30493_11_gram58_run0 : Option (Grid 12) := box30493_11_gram58_run0Rows.map Grid.ofRows
private theorem box30493_11_gram58_run0_eq : (box30493_11_gram52_right.bind (run row30493Orientation.signs 32 0x81baa1b8b8a4b1a4a184b860b16081608650b450845084ba5497b596b975b475b0759574817380738753715374926072756261527632547150616351973175317431923142314031b860b560745074307120312043109185b07554938163806398538653615321534392756263526052763295327032503263519531423140313120)) = box30493_11_gram58_run0 := by decide +kernel

private def box30493_11_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram58_run0.bind (run row30493Orientation.signs 32 0x81baa1b8b8a4b1a4a184b860b16081608650b450845084ba5497b596b975b475b0759574817380738753715374926072756261527632547150616351973175317431))).map Grid.toRows)
private def box30493_11_gram58_run32 : Option (Grid 12) := box30493_11_gram58_run32Rows.map Grid.ofRows
private theorem box30493_11_gram58_run32_eq : (box30493_11_gram58_run0.bind (run row30493Orientation.signs 32 0x81baa1b8b8a4b1a4a184b860b16081608650b450845084ba5497b596b975b475b0759574817380738753715374926072756261527632547150616351973175317431)) = box30493_11_gram58_run32 := by decide +kernel

private def box30493_11_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram58_run32.bind (run row30493Orientation.signs 1 0x81ba))).map Grid.toRows)
private def box30493_11_gram58_run64 : Option (Grid 12) := box30493_11_gram58_run64Rows.map Grid.ofRows
private theorem box30493_11_gram58_run64_eq : (box30493_11_gram58_run32.bind (run row30493Orientation.signs 1 0x81ba)) = box30493_11_gram58_run64 := by decide +kernel

private theorem box30493_11_gram58_run : box30493_11_gram52_right.bind (run row30493Orientation.signs 65 0x81baa1b8b8a4b1a4a184b860b16081608650b450845084ba5497b596b975b475b0759574817380738753715374926072756261527632547150616351973175317431923142314031b860b560745074307120312043109185b07554938163806398538653615321534392756263526052763295327032503263519531423140313120) = box30493_11_gram58_run64 :=
  run_from_eq row30493Orientation.signs 32 33 0x81baa1b8b8a4b1a4a184b860b16081608650b450845084ba5497b596b975b475b0759574817380738753715374926072756261527632547150616351973175317431923142314031b860b560745074307120312043109185b07554938163806398538653615321534392756263526052763295327032503263519531423140313120 box30493_11_gram58_run0_eq (run_from_eq row30493Orientation.signs 32 1 0x81baa1b8b8a4b1a4a184b860b16081608650b450845084ba5497b596b975b475b0759574817380738753715374926072756261527632547150616351973175317431 box30493_11_gram58_run32_eq (box30493_11_gram58_run64_eq))

def box30493_11_gram58 : Tree 12 := .close 65 0x81baa1b8b8a4b1a4a184b860b16081608650b450845084ba5497b596b975b475b0759574817380738753715374926072756261527632547150616351973175317431923142314031b860b560745074307120312043109185b07554938163806398538653615321534392756263526052763295327032503263519531423140313120
private theorem box30493_11_gram58_checked : box30493_11_gram58.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram52_right = true :=
  Tree.checkToFrom_close_eq box30493_11_gram58_run (by decide +kernel)

def box30493_11_gram52 : Tree 12 := .split 10 0x5061876261527650549386532153635295325032 2 3 (92910059407307) box30493_11_gram53 box30493_11_gram58
private theorem box30493_11_gram52_checked : box30493_11_gram52.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram51_left = true :=
  Tree.checkToFrom_split_eq box30493_11_gram52_run box30493_11_gram52_left_eq box30493_11_gram52_right_eq box30493_11_gram53_checked box30493_11_gram58_checked

private theorem box30493_11_gram59_run : box30493_11_gram51_right.bind (run row30493Orientation.signs 0 0x0) = box30493_11_gram51_right :=
  run_from_zero row30493Orientation.signs 0 box30493_11_gram51_right

private def box30493_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram51_right 0 0 2 3 (92910059407307) false).map Grid.toRows)
private def box30493_11_gram59_left : Option (Grid 12) := box30493_11_gram59_leftRows.map Grid.ofRows
private theorem box30493_11_gram59_left_eq : splitChild? row30493Orientation.signs box30493_11_gram51_right 0 0 2 3 (92910059407307) false = box30493_11_gram59_left := by decide +kernel

private def box30493_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram51_right 0 0 2 3 (92910059407307) true).map Grid.toRows)
private def box30493_11_gram59_right : Option (Grid 12) := box30493_11_gram59_rightRows.map Grid.ofRows
private theorem box30493_11_gram59_right_eq : splitChild? row30493Orientation.signs box30493_11_gram51_right 0 0 2 3 (92910059407307) true = box30493_11_gram59_right := by decide +kernel

private def box30493_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram59_left.bind (run row30493Orientation.signs 7 0x7562763276508720712070325032))).map Grid.toRows)
private def box30493_11_gram60_run0 : Option (Grid 12) := box30493_11_gram60_run0Rows.map Grid.ofRows
private theorem box30493_11_gram60_run0_eq : (box30493_11_gram59_left.bind (run row30493Orientation.signs 7 0x7562763276508720712070325032)) = box30493_11_gram60_run0 := by decide +kernel

private theorem box30493_11_gram60_run : box30493_11_gram59_left.bind (run row30493Orientation.signs 7 0x7562763276508720712070325032) = box30493_11_gram60_run0 :=
  box30493_11_gram60_run0_eq

private def box30493_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram60_run0 0 0 3 5 (-99728059999346) false).map Grid.toRows)
private def box30493_11_gram60_left : Option (Grid 12) := box30493_11_gram60_leftRows.map Grid.ofRows
private theorem box30493_11_gram60_left_eq : splitChild? row30493Orientation.signs box30493_11_gram60_run0 0 0 3 5 (-99728059999346) false = box30493_11_gram60_left := by decide +kernel

private def box30493_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram60_run0 0 0 3 5 (-99728059999346) true).map Grid.toRows)
private def box30493_11_gram60_right : Option (Grid 12) := box30493_11_gram60_rightRows.map Grid.ofRows
private theorem box30493_11_gram60_right_eq : splitChild? row30493Orientation.signs box30493_11_gram60_run0 0 0 3 5 (-99728059999346) true = box30493_11_gram60_right := by decide +kernel

private def box30493_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram60_left.bind (run row30493Orientation.signs 1 0x2153))).map Grid.toRows)
private def box30493_11_gram61_run0 : Option (Grid 12) := box30493_11_gram61_run0Rows.map Grid.ofRows
private theorem box30493_11_gram61_run0_eq : (box30493_11_gram60_left.bind (run row30493Orientation.signs 1 0x2153)) = box30493_11_gram61_run0 := by decide +kernel

private theorem box30493_11_gram61_run : box30493_11_gram60_left.bind (run row30493Orientation.signs 1 0x2153) = box30493_11_gram61_run0 :=
  box30493_11_gram61_run0_eq

private def box30493_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram61_run0 0 0 2 3 (88094767335720) false).map Grid.toRows)
private def box30493_11_gram61_left : Option (Grid 12) := box30493_11_gram61_leftRows.map Grid.ofRows
private theorem box30493_11_gram61_left_eq : splitChild? row30493Orientation.signs box30493_11_gram61_run0 0 0 2 3 (88094767335720) false = box30493_11_gram61_left := by decide +kernel

private def box30493_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram61_run0 0 0 2 3 (88094767335720) true).map Grid.toRows)
private def box30493_11_gram61_right : Option (Grid 12) := box30493_11_gram61_rightRows.map Grid.ofRows
private theorem box30493_11_gram61_right_eq : splitChild? row30493Orientation.signs box30493_11_gram61_run0 0 0 2 3 (88094767335720) true = box30493_11_gram61_right := by decide +kernel

private def box30493_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram61_left.bind (run row30493Orientation.signs 32 0x821081baa1b8b1a8b8a0b860b160b0a8a041a185b075a5b34031b860b560a3b8b375b07543924231b860b5608160b07581738073875386538253615343926352605275327032503242313120))).map Grid.toRows)
private def box30493_11_gram62_run0 : Option (Grid 12) := box30493_11_gram62_run0Rows.map Grid.ofRows
private theorem box30493_11_gram62_run0_eq : (box30493_11_gram61_left.bind (run row30493Orientation.signs 32 0x821081baa1b8b1a8b8a0b860b160b0a8a041a185b075a5b34031b860b560a3b8b375b07543924231b860b5608160b07581738073875386538253615343926352605275327032503242313120)) = box30493_11_gram62_run0 := by decide +kernel

private def box30493_11_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram62_run0.bind (run row30493Orientation.signs 6 0x821081baa1b8b1a8b8a0b860))).map Grid.toRows)
private def box30493_11_gram62_run32 : Option (Grid 12) := box30493_11_gram62_run32Rows.map Grid.ofRows
private theorem box30493_11_gram62_run32_eq : (box30493_11_gram62_run0.bind (run row30493Orientation.signs 6 0x821081baa1b8b1a8b8a0b860)) = box30493_11_gram62_run32 := by decide +kernel

private theorem box30493_11_gram62_run : box30493_11_gram61_left.bind (run row30493Orientation.signs 38 0x821081baa1b8b1a8b8a0b860b160b0a8a041a185b075a5b34031b860b560a3b8b375b07543924231b860b5608160b07581738073875386538253615343926352605275327032503242313120) = box30493_11_gram62_run32 :=
  run_from_eq row30493Orientation.signs 32 6 0x821081baa1b8b1a8b8a0b860b160b0a8a041a185b075a5b34031b860b560a3b8b375b07543924231b860b5608160b07581738073875386538253615343926352605275327032503242313120 box30493_11_gram62_run0_eq (box30493_11_gram62_run32_eq)

def box30493_11_gram62 : Tree 12 := .close 38 0x821081baa1b8b1a8b8a0b860b160b0a8a041a185b075a5b34031b860b560a3b8b375b07543924231b860b5608160b07581738073875386538253615343926352605275327032503242313120
private theorem box30493_11_gram62_checked : box30493_11_gram62.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram61_left = true :=
  Tree.checkToFrom_close_eq box30493_11_gram62_run (by decide +kernel)

private def box30493_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram61_right.bind (run row30493Orientation.signs 32 0x821081baa185a5b3b860b560b16081baa3b8b375b075a1b3b153b860b560b16081608650a3b8b375b07560727632b860b5608650b07580738753635260527532703250323120))).map Grid.toRows)
private def box30493_11_gram63_run0 : Option (Grid 12) := box30493_11_gram63_run0Rows.map Grid.ofRows
private theorem box30493_11_gram63_run0_eq : (box30493_11_gram61_right.bind (run row30493Orientation.signs 32 0x821081baa185a5b3b860b560b16081baa3b8b375b075a1b3b153b860b560b16081608650a3b8b375b07560727632b860b5608650b07580738753635260527532703250323120)) = box30493_11_gram63_run0 := by decide +kernel

private def box30493_11_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram63_run0.bind (run row30493Orientation.signs 3 0x821081baa185))).map Grid.toRows)
private def box30493_11_gram63_run32 : Option (Grid 12) := box30493_11_gram63_run32Rows.map Grid.ofRows
private theorem box30493_11_gram63_run32_eq : (box30493_11_gram63_run0.bind (run row30493Orientation.signs 3 0x821081baa185)) = box30493_11_gram63_run32 := by decide +kernel

private theorem box30493_11_gram63_run : box30493_11_gram61_right.bind (run row30493Orientation.signs 35 0x821081baa185a5b3b860b560b16081baa3b8b375b075a1b3b153b860b560b16081608650a3b8b375b07560727632b860b5608650b07580738753635260527532703250323120) = box30493_11_gram63_run32 :=
  run_from_eq row30493Orientation.signs 32 3 0x821081baa185a5b3b860b560b16081baa3b8b375b075a1b3b153b860b560b16081608650a3b8b375b07560727632b860b5608650b07580738753635260527532703250323120 box30493_11_gram63_run0_eq (box30493_11_gram63_run32_eq)

def box30493_11_gram63 : Tree 12 := .close 35 0x821081baa185a5b3b860b560b16081baa3b8b375b075a1b3b153b860b560b16081608650a3b8b375b07560727632b860b5608650b07580738753635260527532703250323120
private theorem box30493_11_gram63_checked : box30493_11_gram63.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram61_right = true :=
  Tree.checkToFrom_close_eq box30493_11_gram63_run (by decide +kernel)

def box30493_11_gram61 : Tree 12 := .split 1 0x2153 2 3 (88094767335720) box30493_11_gram62 box30493_11_gram63
private theorem box30493_11_gram61_checked : box30493_11_gram61.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram60_left = true :=
  Tree.checkToFrom_split_eq box30493_11_gram61_run box30493_11_gram61_left_eq box30493_11_gram61_right_eq box30493_11_gram62_checked box30493_11_gram63_checked

private def box30493_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram60_right.bind (run row30493Orientation.signs 13 0xa3b8b860b160b375b075807387538653b1536352605275325032))).map Grid.toRows)
private def box30493_11_gram64_run0 : Option (Grid 12) := box30493_11_gram64_run0Rows.map Grid.ofRows
private theorem box30493_11_gram64_run0_eq : (box30493_11_gram60_right.bind (run row30493Orientation.signs 13 0xa3b8b860b160b375b075807387538653b1536352605275325032)) = box30493_11_gram64_run0 := by decide +kernel

private theorem box30493_11_gram64_run : box30493_11_gram60_right.bind (run row30493Orientation.signs 13 0xa3b8b860b160b375b075807387538653b1536352605275325032) = box30493_11_gram64_run0 :=
  box30493_11_gram64_run0_eq

private def box30493_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram64_run0 0 0 2 3 (88094767335720) false).map Grid.toRows)
private def box30493_11_gram64_left : Option (Grid 12) := box30493_11_gram64_leftRows.map Grid.ofRows
private theorem box30493_11_gram64_left_eq : splitChild? row30493Orientation.signs box30493_11_gram64_run0 0 0 2 3 (88094767335720) false = box30493_11_gram64_left := by decide +kernel

private def box30493_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram64_run0 0 0 2 3 (88094767335720) true).map Grid.toRows)
private def box30493_11_gram64_right : Option (Grid 12) := box30493_11_gram64_rightRows.map Grid.ofRows
private theorem box30493_11_gram64_right_eq : splitChild? row30493Orientation.signs box30493_11_gram64_run0 0 0 2 3 (88094767335720) true = box30493_11_gram64_right := by decide +kernel

private def box30493_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram64_left.bind (run row30493Orientation.signs 32 0x81bab1a8a185b175a194a5b3a982a280b860b560a3b8b0a8a286a061a6b0a2b3a0414031a0b8a185b3759175b075a5b3a283a0838173b280b860b56071203120a3b89286b375b07598534392b860b5608160615021509286b07597838073986395638753865382536352605275327032503242313120))).map Grid.toRows)
private def box30493_11_gram65_run0 : Option (Grid 12) := box30493_11_gram65_run0Rows.map Grid.ofRows
private theorem box30493_11_gram65_run0_eq : (box30493_11_gram64_left.bind (run row30493Orientation.signs 32 0x81bab1a8a185b175a194a5b3a982a280b860b560a3b8b0a8a286a061a6b0a2b3a0414031a0b8a185b3759175b075a5b3a283a0838173b280b860b56071203120a3b89286b375b07598534392b860b5608160615021509286b07597838073986395638753865382536352605275327032503242313120)) = box30493_11_gram65_run0 := by decide +kernel

private def box30493_11_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram65_run0.bind (run row30493Orientation.signs 27 0x81bab1a8a185b175a194a5b3a982a280b860b560a3b8b0a8a286a061a6b0a2b3a0414031a0b8a185b3759175b075a5b3a283a0838173))).map Grid.toRows)
private def box30493_11_gram65_run32 : Option (Grid 12) := box30493_11_gram65_run32Rows.map Grid.ofRows
private theorem box30493_11_gram65_run32_eq : (box30493_11_gram65_run0.bind (run row30493Orientation.signs 27 0x81bab1a8a185b175a194a5b3a982a280b860b560a3b8b0a8a286a061a6b0a2b3a0414031a0b8a185b3759175b075a5b3a283a0838173)) = box30493_11_gram65_run32 := by decide +kernel

private theorem box30493_11_gram65_run : box30493_11_gram64_left.bind (run row30493Orientation.signs 59 0x81bab1a8a185b175a194a5b3a982a280b860b560a3b8b0a8a286a061a6b0a2b3a0414031a0b8a185b3759175b075a5b3a283a0838173b280b860b56071203120a3b89286b375b07598534392b860b5608160615021509286b07597838073986395638753865382536352605275327032503242313120) = box30493_11_gram65_run32 :=
  run_from_eq row30493Orientation.signs 32 27 0x81bab1a8a185b175a194a5b3a982a280b860b560a3b8b0a8a286a061a6b0a2b3a0414031a0b8a185b3759175b075a5b3a283a0838173b280b860b56071203120a3b89286b375b07598534392b860b5608160615021509286b07597838073986395638753865382536352605275327032503242313120 box30493_11_gram65_run0_eq (box30493_11_gram65_run32_eq)

def box30493_11_gram65 : Tree 12 := .close 59 0x81bab1a8a185b175a194a5b3a982a280b860b560a3b8b0a8a286a061a6b0a2b3a0414031a0b8a185b3759175b075a5b3a283a0838173b280b860b56071203120a3b89286b375b07598534392b860b5608160615021509286b07597838073986395638753865382536352605275327032503242313120
private theorem box30493_11_gram65_checked : box30493_11_gram65.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram64_left = true :=
  Tree.checkToFrom_close_eq box30493_11_gram65_run (by decide +kernel)

private def box30493_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram64_right.bind (run row30493Orientation.signs 32 0xb0a8b075a061a6b0b860b560b0a8a061a6b0a0b8b075a063a0414031a6b0b860b5603120a3b8b075a1b3a08361534392a04142314031a680b860b560b16021503120b375b075a1b3807386532153635260527532703250323120))).map Grid.toRows)
private def box30493_11_gram66_run0 : Option (Grid 12) := box30493_11_gram66_run0Rows.map Grid.ofRows
private theorem box30493_11_gram66_run0_eq : (box30493_11_gram64_right.bind (run row30493Orientation.signs 32 0xb0a8b075a061a6b0b860b560b0a8a061a6b0a0b8b075a063a0414031a6b0b860b5603120a3b8b075a1b3a08361534392a04142314031a680b860b560b16021503120b375b075a1b3807386532153635260527532703250323120)) = box30493_11_gram66_run0 := by decide +kernel

private def box30493_11_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram66_run0.bind (run row30493Orientation.signs 13 0xb0a8b075a061a6b0b860b560b0a8a061a6b0a0b8b075a063a041))).map Grid.toRows)
private def box30493_11_gram66_run32 : Option (Grid 12) := box30493_11_gram66_run32Rows.map Grid.ofRows
private theorem box30493_11_gram66_run32_eq : (box30493_11_gram66_run0.bind (run row30493Orientation.signs 13 0xb0a8b075a061a6b0b860b560b0a8a061a6b0a0b8b075a063a041)) = box30493_11_gram66_run32 := by decide +kernel

private theorem box30493_11_gram66_run : box30493_11_gram64_right.bind (run row30493Orientation.signs 45 0xb0a8b075a061a6b0b860b560b0a8a061a6b0a0b8b075a063a0414031a6b0b860b5603120a3b8b075a1b3a08361534392a04142314031a680b860b560b16021503120b375b075a1b3807386532153635260527532703250323120) = box30493_11_gram66_run32 :=
  run_from_eq row30493Orientation.signs 32 13 0xb0a8b075a061a6b0b860b560b0a8a061a6b0a0b8b075a063a0414031a6b0b860b5603120a3b8b075a1b3a08361534392a04142314031a680b860b560b16021503120b375b075a1b3807386532153635260527532703250323120 box30493_11_gram66_run0_eq (box30493_11_gram66_run32_eq)

def box30493_11_gram66 : Tree 12 := .close 45 0xb0a8b075a061a6b0b860b560b0a8a061a6b0a0b8b075a063a0414031a6b0b860b5603120a3b8b075a1b3a08361534392a04142314031a680b860b560b16021503120b375b075a1b3807386532153635260527532703250323120
private theorem box30493_11_gram66_checked : box30493_11_gram66.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram64_right = true :=
  Tree.checkToFrom_close_eq box30493_11_gram66_run (by decide +kernel)

def box30493_11_gram64 : Tree 12 := .split 13 0xa3b8b860b160b375b075807387538653b1536352605275325032 2 3 (88094767335720) box30493_11_gram65 box30493_11_gram66
private theorem box30493_11_gram64_checked : box30493_11_gram64.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram60_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram64_run box30493_11_gram64_left_eq box30493_11_gram64_right_eq box30493_11_gram65_checked box30493_11_gram66_checked

def box30493_11_gram60 : Tree 12 := .split 7 0x7562763276508720712070325032 3 5 (-99728059999346) box30493_11_gram61 box30493_11_gram64
private theorem box30493_11_gram60_checked : box30493_11_gram60.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram59_left = true :=
  Tree.checkToFrom_split_eq box30493_11_gram60_run box30493_11_gram60_left_eq box30493_11_gram60_right_eq box30493_11_gram61_checked box30493_11_gram64_checked

private def box30493_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram59_right.bind (run row30493Orientation.signs 24 0x745054714031743074534392423140314310439260727562763242317650872071203120549321536352953270325032))).map Grid.toRows)
private def box30493_11_gram67_run0 : Option (Grid 12) := box30493_11_gram67_run0Rows.map Grid.ofRows
private theorem box30493_11_gram67_run0_eq : (box30493_11_gram59_right.bind (run row30493Orientation.signs 24 0x745054714031743074534392423140314310439260727562763242317650872071203120549321536352953270325032)) = box30493_11_gram67_run0 := by decide +kernel

private theorem box30493_11_gram67_run : box30493_11_gram59_right.bind (run row30493Orientation.signs 24 0x745054714031743074534392423140314310439260727562763242317650872071203120549321536352953270325032) = box30493_11_gram67_run0 :=
  box30493_11_gram67_run0_eq

private def box30493_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram67_run0 0 0 3 5 (-99728059999346) false).map Grid.toRows)
private def box30493_11_gram67_left : Option (Grid 12) := box30493_11_gram67_leftRows.map Grid.ofRows
private theorem box30493_11_gram67_left_eq : splitChild? row30493Orientation.signs box30493_11_gram67_run0 0 0 3 5 (-99728059999346) false = box30493_11_gram67_left := by decide +kernel

private def box30493_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram67_run0 0 0 3 5 (-99728059999346) true).map Grid.toRows)
private def box30493_11_gram67_right : Option (Grid 12) := box30493_11_gram67_rightRows.map Grid.ofRows
private theorem box30493_11_gram67_right_eq : splitChild? row30493Orientation.signs box30493_11_gram67_run0 0 0 3 5 (-99728059999346) true = box30493_11_gram67_right := by decide +kernel

private def box30493_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram67_left.bind (run row30493Orientation.signs 32 0x81baa1b8b8a0b860b160b0a8b061a041b8604085b075b1a4a184b560b160865084ba5497b475b07580738753745381534392607275626152763250614231b860b5608160745031205497b0759783807398538753865361532153635295325032))).map Grid.toRows)
private def box30493_11_gram68_run0 : Option (Grid 12) := box30493_11_gram68_run0Rows.map Grid.ofRows
private theorem box30493_11_gram68_run0_eq : (box30493_11_gram67_left.bind (run row30493Orientation.signs 32 0x81baa1b8b8a0b860b160b0a8b061a041b8604085b075b1a4a184b560b160865084ba5497b475b07580738753745381534392607275626152763250614231b860b5608160745031205497b0759783807398538753865361532153635295325032)) = box30493_11_gram68_run0 := by decide +kernel

private def box30493_11_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram68_run0.bind (run row30493Orientation.signs 16 0x81baa1b8b8a0b860b160b0a8b061a041b8604085b075b1a4a184b560b1608650))).map Grid.toRows)
private def box30493_11_gram68_run32 : Option (Grid 12) := box30493_11_gram68_run32Rows.map Grid.ofRows
private theorem box30493_11_gram68_run32_eq : (box30493_11_gram68_run0.bind (run row30493Orientation.signs 16 0x81baa1b8b8a0b860b160b0a8b061a041b8604085b075b1a4a184b560b1608650)) = box30493_11_gram68_run32 := by decide +kernel

private theorem box30493_11_gram68_run : box30493_11_gram67_left.bind (run row30493Orientation.signs 48 0x81baa1b8b8a0b860b160b0a8b061a041b8604085b075b1a4a184b560b160865084ba5497b475b07580738753745381534392607275626152763250614231b860b5608160745031205497b0759783807398538753865361532153635295325032) = box30493_11_gram68_run32 :=
  run_from_eq row30493Orientation.signs 32 16 0x81baa1b8b8a0b860b160b0a8b061a041b8604085b075b1a4a184b560b160865084ba5497b475b07580738753745381534392607275626152763250614231b860b5608160745031205497b0759783807398538753865361532153635295325032 box30493_11_gram68_run0_eq (box30493_11_gram68_run32_eq)

def box30493_11_gram68 : Tree 12 := .close 48 0x81baa1b8b8a0b860b160b0a8b061a041b8604085b075b1a4a184b560b160865084ba5497b475b07580738753745381534392607275626152763250614231b860b5608160745031205497b0759783807398538753865361532153635295325032
private theorem box30493_11_gram68_checked : box30493_11_gram68.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram67_left = true :=
  Tree.checkToFrom_close_eq box30493_11_gram68_run (by decide +kernel)

private def box30493_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram67_right.bind (run row30493Orientation.signs 2 0x74505497))).map Grid.toRows)
private def box30493_11_gram69_run0 : Option (Grid 12) := box30493_11_gram69_run0Rows.map Grid.ofRows
private theorem box30493_11_gram69_run0_eq : (box30493_11_gram67_right.bind (run row30493Orientation.signs 2 0x74505497)) = box30493_11_gram69_run0 := by decide +kernel

private theorem box30493_11_gram69_run : box30493_11_gram67_right.bind (run row30493Orientation.signs 2 0x74505497) = box30493_11_gram69_run0 :=
  box30493_11_gram69_run0_eq

private def box30493_11_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram69_run0 0 0 2 3 (97725351478893) false).map Grid.toRows)
private def box30493_11_gram69_left : Option (Grid 12) := box30493_11_gram69_leftRows.map Grid.ofRows
private theorem box30493_11_gram69_left_eq : splitChild? row30493Orientation.signs box30493_11_gram69_run0 0 0 2 3 (97725351478893) false = box30493_11_gram69_left := by decide +kernel

private def box30493_11_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram69_run0 0 0 2 3 (97725351478893) true).map Grid.toRows)
private def box30493_11_gram69_right : Option (Grid 12) := box30493_11_gram69_rightRows.map Grid.ofRows
private theorem box30493_11_gram69_right_eq : splitChild? row30493Orientation.signs box30493_11_gram69_run0 0 0 2 3 (97725351478893) true = box30493_11_gram69_right := by decide +kernel

private def box30493_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram69_left.bind (run row30493Orientation.signs 32 0x81baa185a5b38173a3b1b860b560b16081bab075b1a4a1b3b860b560b1608160b450a3b85497b375b075b860b560865074507120b07580738753615363526052753270325032))).map Grid.toRows)
private def box30493_11_gram70_run0 : Option (Grid 12) := box30493_11_gram70_run0Rows.map Grid.ofRows
private theorem box30493_11_gram70_run0_eq : (box30493_11_gram69_left.bind (run row30493Orientation.signs 32 0x81baa185a5b38173a3b1b860b560b16081bab075b1a4a1b3b860b560b1608160b450a3b85497b375b075b860b560865074507120b07580738753615363526052753270325032)) = box30493_11_gram70_run0 := by decide +kernel

private def box30493_11_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram70_run0.bind (run row30493Orientation.signs 3 0x81baa185a5b3))).map Grid.toRows)
private def box30493_11_gram70_run32 : Option (Grid 12) := box30493_11_gram70_run32Rows.map Grid.ofRows
private theorem box30493_11_gram70_run32_eq : (box30493_11_gram70_run0.bind (run row30493Orientation.signs 3 0x81baa185a5b3)) = box30493_11_gram70_run32 := by decide +kernel

private theorem box30493_11_gram70_run : box30493_11_gram69_left.bind (run row30493Orientation.signs 35 0x81baa185a5b38173a3b1b860b560b16081bab075b1a4a1b3b860b560b1608160b450a3b85497b375b075b860b560865074507120b07580738753615363526052753270325032) = box30493_11_gram70_run32 :=
  run_from_eq row30493Orientation.signs 32 3 0x81baa185a5b38173a3b1b860b560b16081bab075b1a4a1b3b860b560b1608160b450a3b85497b375b075b860b560865074507120b07580738753615363526052753270325032 box30493_11_gram70_run0_eq (box30493_11_gram70_run32_eq)

def box30493_11_gram70 : Tree 12 := .close 35 0x81baa185a5b38173a3b1b860b560b16081bab075b1a4a1b3b860b560b1608160b450a3b85497b375b075b860b560865074507120b07580738753615363526052753270325032
private theorem box30493_11_gram70_checked : box30493_11_gram70.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram69_left = true :=
  Tree.checkToFrom_close_eq box30493_11_gram70_run (by decide +kernel)

private def box30493_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram69_right.bind (run row30493Orientation.signs 32 0x821081bab1a4a184b860b16081608650845084ba5497b475b07574536153439260727562763250325061b860b5608650745031205497b07597838073875342536153439260727562635298327632953270325032))).map Grid.toRows)
private def box30493_11_gram71_run0 : Option (Grid 12) := box30493_11_gram71_run0Rows.map Grid.ofRows
private theorem box30493_11_gram71_run0_eq : (box30493_11_gram69_right.bind (run row30493Orientation.signs 32 0x821081bab1a4a184b860b16081608650845084ba5497b475b07574536153439260727562763250325061b860b5608650745031205497b07597838073875342536153439260727562635298327632953270325032)) = box30493_11_gram71_run0 := by decide +kernel

private def box30493_11_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram71_run0.bind (run row30493Orientation.signs 10 0x821081bab1a4a184b860b16081608650845084ba))).map Grid.toRows)
private def box30493_11_gram71_run32 : Option (Grid 12) := box30493_11_gram71_run32Rows.map Grid.ofRows
private theorem box30493_11_gram71_run32_eq : (box30493_11_gram71_run0.bind (run row30493Orientation.signs 10 0x821081bab1a4a184b860b16081608650845084ba)) = box30493_11_gram71_run32 := by decide +kernel

private theorem box30493_11_gram71_run : box30493_11_gram69_right.bind (run row30493Orientation.signs 42 0x821081bab1a4a184b860b16081608650845084ba5497b475b07574536153439260727562763250325061b860b5608650745031205497b07597838073875342536153439260727562635298327632953270325032) = box30493_11_gram71_run32 :=
  run_from_eq row30493Orientation.signs 32 10 0x821081bab1a4a184b860b16081608650845084ba5497b475b07574536153439260727562763250325061b860b5608650745031205497b07597838073875342536153439260727562635298327632953270325032 box30493_11_gram71_run0_eq (box30493_11_gram71_run32_eq)

def box30493_11_gram71 : Tree 12 := .close 42 0x821081bab1a4a184b860b16081608650845084ba5497b475b07574536153439260727562763250325061b860b5608650745031205497b07597838073875342536153439260727562635298327632953270325032
private theorem box30493_11_gram71_checked : box30493_11_gram71.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram69_right = true :=
  Tree.checkToFrom_close_eq box30493_11_gram71_run (by decide +kernel)

def box30493_11_gram69 : Tree 12 := .split 2 0x74505497 2 3 (97725351478893) box30493_11_gram70 box30493_11_gram71
private theorem box30493_11_gram69_checked : box30493_11_gram69.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram67_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram69_run box30493_11_gram69_left_eq box30493_11_gram69_right_eq box30493_11_gram70_checked box30493_11_gram71_checked

def box30493_11_gram67 : Tree 12 := .split 24 0x745054714031743074534392423140314310439260727562763242317650872071203120549321536352953270325032 3 5 (-99728059999346) box30493_11_gram68 box30493_11_gram69
private theorem box30493_11_gram67_checked : box30493_11_gram67.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram59_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram67_run box30493_11_gram67_left_eq box30493_11_gram67_right_eq box30493_11_gram68_checked box30493_11_gram69_checked

def box30493_11_gram59 : Tree 12 := .split 0 0x0 2 3 (92910059407307) box30493_11_gram60 box30493_11_gram67
private theorem box30493_11_gram59_checked : box30493_11_gram59.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram51_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram59_run box30493_11_gram59_left_eq box30493_11_gram59_right_eq box30493_11_gram60_checked box30493_11_gram67_checked

def box30493_11_gram51 : Tree 12 := .split 3 0x215398327032 3 5 (-105438220737365) box30493_11_gram52 box30493_11_gram59
theorem box30493_11_gram51_checked : box30493_11_gram51.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram51_run box30493_11_gram51_left_eq box30493_11_gram51_right_eq box30493_11_gram52_checked box30493_11_gram59_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
