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
private def box30493_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram19_right.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_9_gram47_run0 : Option (Grid 12) := box30493_9_gram47_run0Rows.map Grid.ofRows
private theorem box30493_9_gram47_run0_eq : (box30493_9_gram19_right.bind (run row30493Orientation.signs 1 0x7032)) = box30493_9_gram47_run0 := by decide +kernel

private theorem box30493_9_gram47_run : box30493_9_gram19_right.bind (run row30493Orientation.signs 1 0x7032) = box30493_9_gram47_run0 :=
  box30493_9_gram47_run0_eq

private def box30493_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram47_run0 0 0 3 5 (-103889522325758) false).map Grid.toRows)
private def box30493_9_gram47_left : Option (Grid 12) := box30493_9_gram47_leftRows.map Grid.ofRows
private theorem box30493_9_gram47_left_eq : splitChild? row30493Orientation.signs box30493_9_gram47_run0 0 0 3 5 (-103889522325758) false = box30493_9_gram47_left := by decide +kernel

private def box30493_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram47_run0 0 0 3 5 (-103889522325758) true).map Grid.toRows)
private def box30493_9_gram47_right : Option (Grid 12) := box30493_9_gram47_rightRows.map Grid.ofRows
private theorem box30493_9_gram47_right_eq : splitChild? row30493Orientation.signs box30493_9_gram47_run0 0 0 3 5 (-103889522325758) true = box30493_9_gram47_right := by decide +kernel

private def box30493_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram47_left.bind (run row30493Orientation.signs 11 0x43924231765031205493865371532153635295325032))).map Grid.toRows)
private def box30493_9_gram48_run0 : Option (Grid 12) := box30493_9_gram48_run0Rows.map Grid.ofRows
private theorem box30493_9_gram48_run0_eq : (box30493_9_gram47_left.bind (run row30493Orientation.signs 11 0x43924231765031205493865371532153635295325032)) = box30493_9_gram48_run0 := by decide +kernel

private theorem box30493_9_gram48_run : box30493_9_gram47_left.bind (run row30493Orientation.signs 11 0x43924231765031205493865371532153635295325032) = box30493_9_gram48_run0 :=
  box30493_9_gram48_run0_eq

private def box30493_9_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram48_run0 0 0 2 3 (92938953548322) false).map Grid.toRows)
private def box30493_9_gram48_left : Option (Grid 12) := box30493_9_gram48_leftRows.map Grid.ofRows
private theorem box30493_9_gram48_left_eq : splitChild? row30493Orientation.signs box30493_9_gram48_run0 0 0 2 3 (92938953548322) false = box30493_9_gram48_left := by decide +kernel

private def box30493_9_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram48_run0 0 0 2 3 (92938953548322) true).map Grid.toRows)
private def box30493_9_gram48_right : Option (Grid 12) := box30493_9_gram48_rightRows.map Grid.ofRows
private theorem box30493_9_gram48_right_eq : splitChild? row30493Orientation.signs box30493_9_gram48_run0 0 0 2 3 (92938953548322) true = box30493_9_gram48_right := by decide +kernel

private def box30493_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram48_left.bind (run row30493Orientation.signs 6 0x743071204310876270324031))).map Grid.toRows)
private def box30493_9_gram49_run0 : Option (Grid 12) := box30493_9_gram49_run0Rows.map Grid.ofRows
private theorem box30493_9_gram49_run0_eq : (box30493_9_gram48_left.bind (run row30493Orientation.signs 6 0x743071204310876270324031)) = box30493_9_gram49_run0 := by decide +kernel

private theorem box30493_9_gram49_run : box30493_9_gram48_left.bind (run row30493Orientation.signs 6 0x743071204310876270324031) = box30493_9_gram49_run0 :=
  box30493_9_gram49_run0_eq

private def box30493_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram49_run0 0 0 3 5 (-109644673430318) false).map Grid.toRows)
private def box30493_9_gram49_left : Option (Grid 12) := box30493_9_gram49_leftRows.map Grid.ofRows
private theorem box30493_9_gram49_left_eq : splitChild? row30493Orientation.signs box30493_9_gram49_run0 0 0 3 5 (-109644673430318) false = box30493_9_gram49_left := by decide +kernel

private def box30493_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram49_run0 0 0 3 5 (-109644673430318) true).map Grid.toRows)
private def box30493_9_gram49_right : Option (Grid 12) := box30493_9_gram49_rightRows.map Grid.ofRows
private theorem box30493_9_gram49_right_eq : splitChild? row30493Orientation.signs box30493_9_gram49_run0 0 0 3 5 (-109644673430318) true = box30493_9_gram49_right := by decide +kernel

private def box30493_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram49_left.bind (run row30493Orientation.signs 32 0xb0a8b075a061a6b0b860b560a0b8b0a8a085a584a0415480b86084ba4085b475b075a1845480b5608650745084bab475b07574534392547150614231b860b560865074507430b0758073875374538153439260727562615276325471506163517531743142314031312081736153215363525032))).map Grid.toRows)
private def box30493_9_gram50_run0 : Option (Grid 12) := box30493_9_gram50_run0Rows.map Grid.ofRows
private theorem box30493_9_gram50_run0_eq : (box30493_9_gram49_left.bind (run row30493Orientation.signs 32 0xb0a8b075a061a6b0b860b560a0b8b0a8a085a584a0415480b86084ba4085b475b075a1845480b5608650745084bab475b07574534392547150614231b860b560865074507430b0758073875374538153439260727562615276325471506163517531743142314031312081736153215363525032)) = box30493_9_gram50_run0 := by decide +kernel

private def box30493_9_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram50_run0.bind (run row30493Orientation.signs 26 0xb0a8b075a061a6b0b860b560a0b8b0a8a085a584a0415480b86084ba4085b475b075a1845480b5608650745084bab475b0757453))).map Grid.toRows)
private def box30493_9_gram50_run32 : Option (Grid 12) := box30493_9_gram50_run32Rows.map Grid.ofRows
private theorem box30493_9_gram50_run32_eq : (box30493_9_gram50_run0.bind (run row30493Orientation.signs 26 0xb0a8b075a061a6b0b860b560a0b8b0a8a085a584a0415480b86084ba4085b475b075a1845480b5608650745084bab475b0757453)) = box30493_9_gram50_run32 := by decide +kernel

private theorem box30493_9_gram50_run : box30493_9_gram49_left.bind (run row30493Orientation.signs 58 0xb0a8b075a061a6b0b860b560a0b8b0a8a085a584a0415480b86084ba4085b475b075a1845480b5608650745084bab475b07574534392547150614231b860b560865074507430b0758073875374538153439260727562615276325471506163517531743142314031312081736153215363525032) = box30493_9_gram50_run32 :=
  run_from_eq row30493Orientation.signs 32 26 0xb0a8b075a061a6b0b860b560a0b8b0a8a085a584a0415480b86084ba4085b475b075a1845480b5608650745084bab475b07574534392547150614231b860b560865074507430b0758073875374538153439260727562615276325471506163517531743142314031312081736153215363525032 box30493_9_gram50_run0_eq (box30493_9_gram50_run32_eq)

def box30493_9_gram50 : Tree 12 := .close 58 0xb0a8b075a061a6b0b860b560a0b8b0a8a085a584a0415480b86084ba4085b475b075a1845480b5608650745084bab475b07574534392547150614231b860b560865074507430b0758073875374538153439260727562615276325471506163517531743142314031312081736153215363525032
private theorem box30493_9_gram50_checked : box30493_9_gram50.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram49_left = true :=
  Tree.checkToFrom_close_eq box30493_9_gram50_run (by decide +kernel)

private def box30493_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram49_right.bind (run row30493Orientation.signs 5 0x54717562763274536352))).map Grid.toRows)
private def box30493_9_gram51_run0 : Option (Grid 12) := box30493_9_gram51_run0Rows.map Grid.ofRows
private theorem box30493_9_gram51_run0_eq : (box30493_9_gram49_right.bind (run row30493Orientation.signs 5 0x54717562763274536352)) = box30493_9_gram51_run0 := by decide +kernel

private theorem box30493_9_gram51_run : box30493_9_gram49_right.bind (run row30493Orientation.signs 5 0x54717562763274536352) = box30493_9_gram51_run0 :=
  box30493_9_gram51_run0_eq

private def box30493_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram51_run0 0 0 2 3 (87965985927864) false).map Grid.toRows)
private def box30493_9_gram51_left : Option (Grid 12) := box30493_9_gram51_leftRows.map Grid.ofRows
private theorem box30493_9_gram51_left_eq : splitChild? row30493Orientation.signs box30493_9_gram51_run0 0 0 2 3 (87965985927864) false = box30493_9_gram51_left := by decide +kernel

private def box30493_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram51_run0 0 0 2 3 (87965985927864) true).map Grid.toRows)
private def box30493_9_gram51_right : Option (Grid 12) := box30493_9_gram51_rightRows.map Grid.ofRows
private theorem box30493_9_gram51_right_eq : splitChild? row30493Orientation.signs box30493_9_gram51_run0 0 0 2 3 (87965985927864) true = box30493_9_gram51_right := by decide +kernel

private def box30493_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram51_left.bind (run row30493Orientation.signs 32 0xa4b5b4a5b475a5b3a58174815481a3818451b560745084ba81baa3b8a1854085b375b075a5b3b860b560b160b45084baa3b8b375b0755471b860b56081608650b45074307120b075817380738753865374536153439263526052753270325032423140313120))).map Grid.toRows)
private def box30493_9_gram52_run0 : Option (Grid 12) := box30493_9_gram52_run0Rows.map Grid.ofRows
private theorem box30493_9_gram52_run0_eq : (box30493_9_gram51_left.bind (run row30493Orientation.signs 32 0xa4b5b4a5b475a5b3a58174815481a3818451b560745084ba81baa3b8a1854085b375b075a5b3b860b560b160b45084baa3b8b375b0755471b860b56081608650b45074307120b075817380738753865374536153439263526052753270325032423140313120)) = box30493_9_gram52_run0 := by decide +kernel

private def box30493_9_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram52_run0.bind (run row30493Orientation.signs 19 0xa4b5b4a5b475a5b3a58174815481a3818451b560745084ba81baa3b8a1854085b375b075a5b3))).map Grid.toRows)
private def box30493_9_gram52_run32 : Option (Grid 12) := box30493_9_gram52_run32Rows.map Grid.ofRows
private theorem box30493_9_gram52_run32_eq : (box30493_9_gram52_run0.bind (run row30493Orientation.signs 19 0xa4b5b4a5b475a5b3a58174815481a3818451b560745084ba81baa3b8a1854085b375b075a5b3)) = box30493_9_gram52_run32 := by decide +kernel

private theorem box30493_9_gram52_run : box30493_9_gram51_left.bind (run row30493Orientation.signs 51 0xa4b5b4a5b475a5b3a58174815481a3818451b560745084ba81baa3b8a1854085b375b075a5b3b860b560b160b45084baa3b8b375b0755471b860b56081608650b45074307120b075817380738753865374536153439263526052753270325032423140313120) = box30493_9_gram52_run32 :=
  run_from_eq row30493Orientation.signs 32 19 0xa4b5b4a5b475a5b3a58174815481a3818451b560745084ba81baa3b8a1854085b375b075a5b3b860b560b160b45084baa3b8b375b0755471b860b56081608650b45074307120b075817380738753865374536153439263526052753270325032423140313120 box30493_9_gram52_run0_eq (box30493_9_gram52_run32_eq)

def box30493_9_gram52 : Tree 12 := .close 51 0xa4b5b4a5b475a5b3a58174815481a3818451b560745084ba81baa3b8a1854085b375b075a5b3b860b560b160b45084baa3b8b375b0755471b860b56081608650b45074307120b075817380738753865374536153439263526052753270325032423140313120
private theorem box30493_9_gram52_checked : box30493_9_gram52.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram51_left = true :=
  Tree.checkToFrom_close_eq box30493_9_gram52_run (by decide +kernel)

private def box30493_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram51_right.bind (run row30493Orientation.signs 32 0x81baa184b16084ba81bab475b075a1b3b1535480b860b560b160745084baa3b85497b475b375b0758173745360727632b860b560865074507430712031204310b07580738753215343926072635276329532753270325032423140313120))).map Grid.toRows)
private def box30493_9_gram53_run0 : Option (Grid 12) := box30493_9_gram53_run0Rows.map Grid.ofRows
private theorem box30493_9_gram53_run0_eq : (box30493_9_gram51_right.bind (run row30493Orientation.signs 32 0x81baa184b16084ba81bab475b075a1b3b1535480b860b560b160745084baa3b85497b475b375b0758173745360727632b860b560865074507430712031204310b07580738753215343926072635276329532753270325032423140313120)) = box30493_9_gram53_run0 := by decide +kernel

private def box30493_9_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram53_run0.bind (run row30493Orientation.signs 15 0x81baa184b16084ba81bab475b075a1b3b1535480b860b560b160745084ba))).map Grid.toRows)
private def box30493_9_gram53_run32 : Option (Grid 12) := box30493_9_gram53_run32Rows.map Grid.ofRows
private theorem box30493_9_gram53_run32_eq : (box30493_9_gram53_run0.bind (run row30493Orientation.signs 15 0x81baa184b16084ba81bab475b075a1b3b1535480b860b560b160745084ba)) = box30493_9_gram53_run32 := by decide +kernel

private theorem box30493_9_gram53_run : box30493_9_gram51_right.bind (run row30493Orientation.signs 47 0x81baa184b16084ba81bab475b075a1b3b1535480b860b560b160745084baa3b85497b475b375b0758173745360727632b860b560865074507430712031204310b07580738753215343926072635276329532753270325032423140313120) = box30493_9_gram53_run32 :=
  run_from_eq row30493Orientation.signs 32 15 0x81baa184b16084ba81bab475b075a1b3b1535480b860b560b160745084baa3b85497b475b375b0758173745360727632b860b560865074507430712031204310b07580738753215343926072635276329532753270325032423140313120 box30493_9_gram53_run0_eq (box30493_9_gram53_run32_eq)

def box30493_9_gram53 : Tree 12 := .close 47 0x81baa184b16084ba81bab475b075a1b3b1535480b860b560b160745084baa3b85497b475b375b0758173745360727632b860b560865074507430712031204310b07580738753215343926072635276329532753270325032423140313120
private theorem box30493_9_gram53_checked : box30493_9_gram53.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram51_right = true :=
  Tree.checkToFrom_close_eq box30493_9_gram53_run (by decide +kernel)

def box30493_9_gram51 : Tree 12 := .split 5 0x54717562763274536352 2 3 (87965985927864) box30493_9_gram52 box30493_9_gram53
private theorem box30493_9_gram51_checked : box30493_9_gram51.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram49_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram51_run box30493_9_gram51_left_eq box30493_9_gram51_right_eq box30493_9_gram52_checked box30493_9_gram53_checked

def box30493_9_gram49 : Tree 12 := .split 6 0x743071204310876270324031 3 5 (-109644673430318) box30493_9_gram50 box30493_9_gram51
private theorem box30493_9_gram49_checked : box30493_9_gram49.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram48_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram49_run box30493_9_gram49_left_eq box30493_9_gram49_right_eq box30493_9_gram50_checked box30493_9_gram51_checked

private def box30493_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram48_right.bind (run row30493Orientation.signs 32 0x81bab8a4b1a4a184b1608160b450845084ba5497b475b0757492506142314031b860b560865074505497b075817380738753607275626152763250619731745074307120312043109165549361532153439287626352953270325032423140313120))).map Grid.toRows)
private def box30493_9_gram54_run0 : Option (Grid 12) := box30493_9_gram54_run0Rows.map Grid.ofRows
private theorem box30493_9_gram54_run0_eq : (box30493_9_gram48_right.bind (run row30493Orientation.signs 32 0x81bab8a4b1a4a184b1608160b450845084ba5497b475b0757492506142314031b860b560865074505497b075817380738753607275626152763250619731745074307120312043109165549361532153439287626352953270325032423140313120)) = box30493_9_gram54_run0 := by decide +kernel

private def box30493_9_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram54_run0.bind (run row30493Orientation.signs 17 0x81bab8a4b1a4a184b1608160b450845084ba5497b475b0757492506142314031b860))).map Grid.toRows)
private def box30493_9_gram54_run32 : Option (Grid 12) := box30493_9_gram54_run32Rows.map Grid.ofRows
private theorem box30493_9_gram54_run32_eq : (box30493_9_gram54_run0.bind (run row30493Orientation.signs 17 0x81bab8a4b1a4a184b1608160b450845084ba5497b475b0757492506142314031b860)) = box30493_9_gram54_run32 := by decide +kernel

private theorem box30493_9_gram54_run : box30493_9_gram48_right.bind (run row30493Orientation.signs 49 0x81bab8a4b1a4a184b1608160b450845084ba5497b475b0757492506142314031b860b560865074505497b075817380738753607275626152763250619731745074307120312043109165549361532153439287626352953270325032423140313120) = box30493_9_gram54_run32 :=
  run_from_eq row30493Orientation.signs 32 17 0x81bab8a4b1a4a184b1608160b450845084ba5497b475b0757492506142314031b860b560865074505497b075817380738753607275626152763250619731745074307120312043109165549361532153439287626352953270325032423140313120 box30493_9_gram54_run0_eq (box30493_9_gram54_run32_eq)

def box30493_9_gram54 : Tree 12 := .close 49 0x81bab8a4b1a4a184b1608160b450845084ba5497b475b0757492506142314031b860b560865074505497b075817380738753607275626152763250619731745074307120312043109165549361532153439287626352953270325032423140313120
private theorem box30493_9_gram54_checked : box30493_9_gram54.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram48_right = true :=
  Tree.checkToFrom_close_eq box30493_9_gram54_run (by decide +kernel)

def box30493_9_gram48 : Tree 12 := .split 11 0x43924231765031205493865371532153635295325032 2 3 (92938953548322) box30493_9_gram49 box30493_9_gram54
private theorem box30493_9_gram48_checked : box30493_9_gram48.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram47_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram48_run box30493_9_gram48_left_eq box30493_9_gram48_right_eq box30493_9_gram49_checked box30493_9_gram54_checked

private def box30493_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram47_right.bind (run row30493Orientation.signs 1 0x9853))).map Grid.toRows)
private def box30493_9_gram55_run0 : Option (Grid 12) := box30493_9_gram55_run0Rows.map Grid.ofRows
private theorem box30493_9_gram55_run0_eq : (box30493_9_gram47_right.bind (run row30493Orientation.signs 1 0x9853)) = box30493_9_gram55_run0 := by decide +kernel

private theorem box30493_9_gram55_run : box30493_9_gram47_right.bind (run row30493Orientation.signs 1 0x9853) = box30493_9_gram55_run0 :=
  box30493_9_gram55_run0_eq

private def box30493_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram55_run0 0 0 2 3 (92938953548322) false).map Grid.toRows)
private def box30493_9_gram55_left : Option (Grid 12) := box30493_9_gram55_leftRows.map Grid.ofRows
private theorem box30493_9_gram55_left_eq : splitChild? row30493Orientation.signs box30493_9_gram55_run0 0 0 2 3 (92938953548322) false = box30493_9_gram55_left := by decide +kernel

private def box30493_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram55_run0 0 0 2 3 (92938953548322) true).map Grid.toRows)
private def box30493_9_gram55_right : Option (Grid 12) := box30493_9_gram55_rightRows.map Grid.ofRows
private theorem box30493_9_gram55_right_eq : splitChild? row30493Orientation.signs box30493_9_gram55_run0 0 0 2 3 (92938953548322) true = box30493_9_gram55_right := by decide +kernel

private def box30493_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram55_left.bind (run row30493Orientation.signs 2 0x87927032))).map Grid.toRows)
private def box30493_9_gram56_run0 : Option (Grid 12) := box30493_9_gram56_run0Rows.map Grid.ofRows
private theorem box30493_9_gram56_run0_eq : (box30493_9_gram55_left.bind (run row30493Orientation.signs 2 0x87927032)) = box30493_9_gram56_run0 := by decide +kernel

private theorem box30493_9_gram56_run : box30493_9_gram55_left.bind (run row30493Orientation.signs 2 0x87927032) = box30493_9_gram56_run0 :=
  box30493_9_gram56_run0_eq

private def box30493_9_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram56_run0 0 0 3 5 (-98134371221198) false).map Grid.toRows)
private def box30493_9_gram56_left : Option (Grid 12) := box30493_9_gram56_leftRows.map Grid.ofRows
private theorem box30493_9_gram56_left_eq : splitChild? row30493Orientation.signs box30493_9_gram56_run0 0 0 3 5 (-98134371221198) false = box30493_9_gram56_left := by decide +kernel

private def box30493_9_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram56_run0 0 0 3 5 (-98134371221198) true).map Grid.toRows)
private def box30493_9_gram56_right : Option (Grid 12) := box30493_9_gram56_rightRows.map Grid.ofRows
private theorem box30493_9_gram56_right_eq : splitChild? row30493Orientation.signs box30493_9_gram56_run0 0 0 3 5 (-98134371221198) true = box30493_9_gram56_right := by decide +kernel

private def box30493_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram56_left.bind (run row30493Orientation.signs 1 0x2153))).map Grid.toRows)
private def box30493_9_gram57_run0 : Option (Grid 12) := box30493_9_gram57_run0Rows.map Grid.ofRows
private theorem box30493_9_gram57_run0_eq : (box30493_9_gram56_left.bind (run row30493Orientation.signs 1 0x2153)) = box30493_9_gram57_run0 := by decide +kernel

private theorem box30493_9_gram57_run : box30493_9_gram56_left.bind (run row30493Orientation.signs 1 0x2153) = box30493_9_gram57_run0 :=
  box30493_9_gram57_run0_eq

private def box30493_9_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram57_run0 0 0 2 3 (87965985927864) false).map Grid.toRows)
private def box30493_9_gram57_left : Option (Grid 12) := box30493_9_gram57_leftRows.map Grid.ofRows
private theorem box30493_9_gram57_left_eq : splitChild? row30493Orientation.signs box30493_9_gram57_run0 0 0 2 3 (87965985927864) false = box30493_9_gram57_left := by decide +kernel

private def box30493_9_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram57_run0 0 0 2 3 (87965985927864) true).map Grid.toRows)
private def box30493_9_gram57_right : Option (Grid 12) := box30493_9_gram57_rightRows.map Grid.ofRows
private theorem box30493_9_gram57_right_eq : splitChild? row30493Orientation.signs box30493_9_gram57_run0 0 0 2 3 (87965985927864) true = box30493_9_gram57_right := by decide +kernel

private def box30493_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram57_left.bind (run row30493Orientation.signs 25 0x81baa185a5b38173b560b1603120a3b8b375b175b075b860b560816061507120b07580738753865363526052753270325032))).map Grid.toRows)
private def box30493_9_gram58_run0 : Option (Grid 12) := box30493_9_gram58_run0Rows.map Grid.ofRows
private theorem box30493_9_gram58_run0_eq : (box30493_9_gram57_left.bind (run row30493Orientation.signs 25 0x81baa185a5b38173b560b1603120a3b8b375b175b075b860b560816061507120b07580738753865363526052753270325032)) = box30493_9_gram58_run0 := by decide +kernel

private theorem box30493_9_gram58_run : box30493_9_gram57_left.bind (run row30493Orientation.signs 25 0x81baa185a5b38173b560b1603120a3b8b375b175b075b860b560816061507120b07580738753865363526052753270325032) = box30493_9_gram58_run0 :=
  box30493_9_gram58_run0_eq

def box30493_9_gram58 : Tree 12 := .close 25 0x81baa185a5b38173b560b1603120a3b8b375b175b075b860b560816061507120b07580738753865363526052753270325032
private theorem box30493_9_gram58_checked : box30493_9_gram58.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram57_left = true :=
  Tree.checkToFrom_close_eq box30493_9_gram58_run (by decide +kernel)

private def box30493_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram57_right.bind (run row30493Orientation.signs 28 0x81baa185a5b3b860b560b1608160a3b8b1a8b375b07581736153b860b560865071203120b075807387538653215363526052753270325032))).map Grid.toRows)
private def box30493_9_gram59_run0 : Option (Grid 12) := box30493_9_gram59_run0Rows.map Grid.ofRows
private theorem box30493_9_gram59_run0_eq : (box30493_9_gram57_right.bind (run row30493Orientation.signs 28 0x81baa185a5b3b860b560b1608160a3b8b1a8b375b07581736153b860b560865071203120b075807387538653215363526052753270325032)) = box30493_9_gram59_run0 := by decide +kernel

private theorem box30493_9_gram59_run : box30493_9_gram57_right.bind (run row30493Orientation.signs 28 0x81baa185a5b3b860b560b1608160a3b8b1a8b375b07581736153b860b560865071203120b075807387538653215363526052753270325032) = box30493_9_gram59_run0 :=
  box30493_9_gram59_run0_eq

def box30493_9_gram59 : Tree 12 := .close 28 0x81baa185a5b3b860b560b1608160a3b8b1a8b375b07581736153b860b560865071203120b075807387538653215363526052753270325032
private theorem box30493_9_gram59_checked : box30493_9_gram59.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram57_right = true :=
  Tree.checkToFrom_close_eq box30493_9_gram59_run (by decide +kernel)

def box30493_9_gram57 : Tree 12 := .split 1 0x2153 2 3 (87965985927864) box30493_9_gram58 box30493_9_gram59
private theorem box30493_9_gram57_checked : box30493_9_gram57.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram56_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram57_run box30493_9_gram57_left_eq box30493_9_gram57_right_eq box30493_9_gram58_checked box30493_9_gram59_checked

private def box30493_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram56_right.bind (run row30493Orientation.signs 9 0xb860b0758073875386536352605275325032))).map Grid.toRows)
private def box30493_9_gram60_run0 : Option (Grid 12) := box30493_9_gram60_run0Rows.map Grid.ofRows
private theorem box30493_9_gram60_run0_eq : (box30493_9_gram56_right.bind (run row30493Orientation.signs 9 0xb860b0758073875386536352605275325032)) = box30493_9_gram60_run0 := by decide +kernel

private theorem box30493_9_gram60_run : box30493_9_gram56_right.bind (run row30493Orientation.signs 9 0xb860b0758073875386536352605275325032) = box30493_9_gram60_run0 :=
  box30493_9_gram60_run0_eq

private def box30493_9_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram60_run0 0 0 2 3 (87965985927864) false).map Grid.toRows)
private def box30493_9_gram60_left : Option (Grid 12) := box30493_9_gram60_leftRows.map Grid.ofRows
private theorem box30493_9_gram60_left_eq : splitChild? row30493Orientation.signs box30493_9_gram60_run0 0 0 2 3 (87965985927864) false = box30493_9_gram60_left := by decide +kernel

private def box30493_9_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram60_run0 0 0 2 3 (87965985927864) true).map Grid.toRows)
private def box30493_9_gram60_right : Option (Grid 12) := box30493_9_gram60_rightRows.map Grid.ofRows
private theorem box30493_9_gram60_right_eq : splitChild? row30493Orientation.signs box30493_9_gram60_run0 0 0 2 3 (87965985927864) true = box30493_9_gram60_right := by decide +kernel

private def box30493_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram60_left.bind (run row30493Orientation.signs 31 0x81baa185b175a5b3b1a3b56071203120a3b8a185b375b175b075a5b38173b860b5608160215071203120a3b8b375b0758653215363526052753270325032))).map Grid.toRows)
private def box30493_9_gram61_run0 : Option (Grid 12) := box30493_9_gram61_run0Rows.map Grid.ofRows
private theorem box30493_9_gram61_run0_eq : (box30493_9_gram60_left.bind (run row30493Orientation.signs 31 0x81baa185b175a5b3b1a3b56071203120a3b8a185b375b175b075a5b38173b860b5608160215071203120a3b8b375b0758653215363526052753270325032)) = box30493_9_gram61_run0 := by decide +kernel

private theorem box30493_9_gram61_run : box30493_9_gram60_left.bind (run row30493Orientation.signs 31 0x81baa185b175a5b3b1a3b56071203120a3b8a185b375b175b075a5b38173b860b5608160215071203120a3b8b375b0758653215363526052753270325032) = box30493_9_gram61_run0 :=
  box30493_9_gram61_run0_eq

def box30493_9_gram61 : Tree 12 := .close 31 0x81baa185b175a5b3b1a3b56071203120a3b8a185b375b175b075a5b38173b860b5608160215071203120a3b8b375b0758653215363526052753270325032
private theorem box30493_9_gram61_checked : box30493_9_gram61.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram60_left = true :=
  Tree.checkToFrom_close_eq box30493_9_gram61_run (by decide +kernel)

private def box30493_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram60_right.bind (run row30493Orientation.signs 23 0x81bab1a8a185a5b38173b16071203120a3b8b375b075b860b5608160b07580738653215363526052753270325032))).map Grid.toRows)
private def box30493_9_gram62_run0 : Option (Grid 12) := box30493_9_gram62_run0Rows.map Grid.ofRows
private theorem box30493_9_gram62_run0_eq : (box30493_9_gram60_right.bind (run row30493Orientation.signs 23 0x81bab1a8a185a5b38173b16071203120a3b8b375b075b860b5608160b07580738653215363526052753270325032)) = box30493_9_gram62_run0 := by decide +kernel

private theorem box30493_9_gram62_run : box30493_9_gram60_right.bind (run row30493Orientation.signs 23 0x81bab1a8a185a5b38173b16071203120a3b8b375b075b860b5608160b07580738653215363526052753270325032) = box30493_9_gram62_run0 :=
  box30493_9_gram62_run0_eq

def box30493_9_gram62 : Tree 12 := .close 23 0x81bab1a8a185a5b38173b16071203120a3b8b375b075b860b5608160b07580738653215363526052753270325032
private theorem box30493_9_gram62_checked : box30493_9_gram62.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram60_right = true :=
  Tree.checkToFrom_close_eq box30493_9_gram62_run (by decide +kernel)

def box30493_9_gram60 : Tree 12 := .split 9 0xb860b0758073875386536352605275325032 2 3 (87965985927864) box30493_9_gram61 box30493_9_gram62
private theorem box30493_9_gram60_checked : box30493_9_gram60.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram56_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram60_run box30493_9_gram60_left_eq box30493_9_gram60_right_eq box30493_9_gram61_checked box30493_9_gram62_checked

def box30493_9_gram56 : Tree 12 := .split 2 0x87927032 3 5 (-98134371221198) box30493_9_gram57 box30493_9_gram60
private theorem box30493_9_gram56_checked : box30493_9_gram56.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram55_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram56_run box30493_9_gram56_left_eq box30493_9_gram56_right_eq box30493_9_gram57_checked box30493_9_gram60_checked

private def box30493_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram55_right.bind (run row30493Orientation.signs 13 0x6410403143926072763242317650872031202153983270325032))).map Grid.toRows)
private def box30493_9_gram63_run0 : Option (Grid 12) := box30493_9_gram63_run0Rows.map Grid.ofRows
private theorem box30493_9_gram63_run0_eq : (box30493_9_gram55_right.bind (run row30493Orientation.signs 13 0x6410403143926072763242317650872031202153983270325032)) = box30493_9_gram63_run0 := by decide +kernel

private theorem box30493_9_gram63_run : box30493_9_gram55_right.bind (run row30493Orientation.signs 13 0x6410403143926072763242317650872031202153983270325032) = box30493_9_gram63_run0 :=
  box30493_9_gram63_run0_eq

private def box30493_9_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram63_run0 0 0 3 5 (-98134371221198) false).map Grid.toRows)
private def box30493_9_gram63_left : Option (Grid 12) := box30493_9_gram63_leftRows.map Grid.ofRows
private theorem box30493_9_gram63_left_eq : splitChild? row30493Orientation.signs box30493_9_gram63_run0 0 0 3 5 (-98134371221198) false = box30493_9_gram63_left := by decide +kernel

private def box30493_9_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram63_run0 0 0 3 5 (-98134371221198) true).map Grid.toRows)
private def box30493_9_gram63_right : Option (Grid 12) := box30493_9_gram63_rightRows.map Grid.ofRows
private theorem box30493_9_gram63_right_eq : splitChild? row30493Orientation.signs box30493_9_gram63_run0 0 0 3 5 (-98134371221198) true = box30493_9_gram63_right := by decide +kernel

private def box30493_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram63_left.bind (run row30493Orientation.signs 32 0x821081baa1b8b1a4b8a0b860b160b475b075b061a0415480b560b160745084ba549774b54085b475b075b1a4a184b5608650b450745084ba549774b5b475b075745343925061543142314031b860b5608650745074304310b07597838073875381536153439260727562763250614231403181603120549661532153635295325032))).map Grid.toRows)
private def box30493_9_gram64_run0 : Option (Grid 12) := box30493_9_gram64_run0Rows.map Grid.ofRows
private theorem box30493_9_gram64_run0_eq : (box30493_9_gram63_left.bind (run row30493Orientation.signs 32 0x821081baa1b8b1a4b8a0b860b160b475b075b061a0415480b560b160745084ba549774b54085b475b075b1a4a184b5608650b450745084ba549774b5b475b075745343925061543142314031b860b5608650745074304310b07597838073875381536153439260727562763250614231403181603120549661532153635295325032)) = box30493_9_gram64_run0 := by decide +kernel

private def box30493_9_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram64_run0.bind (run row30493Orientation.signs 32 0x821081baa1b8b1a4b8a0b860b160b475b075b061a0415480b560b160745084ba549774b54085b475b075b1a4a184b5608650b450745084ba549774b5b475b0757453))).map Grid.toRows)
private def box30493_9_gram64_run32 : Option (Grid 12) := box30493_9_gram64_run32Rows.map Grid.ofRows
private theorem box30493_9_gram64_run32_eq : (box30493_9_gram64_run0.bind (run row30493Orientation.signs 32 0x821081baa1b8b1a4b8a0b860b160b475b075b061a0415480b560b160745084ba549774b54085b475b075b1a4a184b5608650b450745084ba549774b5b475b0757453)) = box30493_9_gram64_run32 := by decide +kernel

private def box30493_9_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram64_run32.bind (run row30493Orientation.signs 1 0x8210))).map Grid.toRows)
private def box30493_9_gram64_run64 : Option (Grid 12) := box30493_9_gram64_run64Rows.map Grid.ofRows
private theorem box30493_9_gram64_run64_eq : (box30493_9_gram64_run32.bind (run row30493Orientation.signs 1 0x8210)) = box30493_9_gram64_run64 := by decide +kernel

private theorem box30493_9_gram64_run : box30493_9_gram63_left.bind (run row30493Orientation.signs 65 0x821081baa1b8b1a4b8a0b860b160b475b075b061a0415480b560b160745084ba549774b54085b475b075b1a4a184b5608650b450745084ba549774b5b475b075745343925061543142314031b860b5608650745074304310b07597838073875381536153439260727562763250614231403181603120549661532153635295325032) = box30493_9_gram64_run64 :=
  run_from_eq row30493Orientation.signs 32 33 0x821081baa1b8b1a4b8a0b860b160b475b075b061a0415480b560b160745084ba549774b54085b475b075b1a4a184b5608650b450745084ba549774b5b475b075745343925061543142314031b860b5608650745074304310b07597838073875381536153439260727562763250614231403181603120549661532153635295325032 box30493_9_gram64_run0_eq (run_from_eq row30493Orientation.signs 32 1 0x821081baa1b8b1a4b8a0b860b160b475b075b061a0415480b560b160745084ba549774b54085b475b075b1a4a184b5608650b450745084ba549774b5b475b0757453 box30493_9_gram64_run32_eq (box30493_9_gram64_run64_eq))

def box30493_9_gram64 : Tree 12 := .close 65 0x821081baa1b8b1a4b8a0b860b160b475b075b061a0415480b560b160745084ba549774b54085b475b075b1a4a184b5608650b450745084ba549774b5b475b075745343925061543142314031b860b5608650745074304310b07597838073875381536153439260727562763250614231403181603120549661532153635295325032
private theorem box30493_9_gram64_checked : box30493_9_gram64.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram63_left = true :=
  Tree.checkToFrom_close_eq box30493_9_gram64_run (by decide +kernel)

private theorem box30493_9_gram65_run : box30493_9_gram63_right.bind (run row30493Orientation.signs 0 0x0) = box30493_9_gram63_right :=
  run_from_zero row30493Orientation.signs 0 box30493_9_gram63_right

private def box30493_9_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram63_right 0 0 2 3 (97911921168780) false).map Grid.toRows)
private def box30493_9_gram65_left : Option (Grid 12) := box30493_9_gram65_leftRows.map Grid.ofRows
private theorem box30493_9_gram65_left_eq : splitChild? row30493Orientation.signs box30493_9_gram63_right 0 0 2 3 (97911921168780) false = box30493_9_gram65_left := by decide +kernel

private def box30493_9_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram63_right 0 0 2 3 (97911921168780) true).map Grid.toRows)
private def box30493_9_gram65_right : Option (Grid 12) := box30493_9_gram65_rightRows.map Grid.ofRows
private theorem box30493_9_gram65_right_eq : splitChild? row30493Orientation.signs box30493_9_gram63_right 0 0 2 3 (97911921168780) true = box30493_9_gram65_right := by decide +kernel

private def box30493_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram65_left.bind (run row30493Orientation.signs 26 0x81baa185a5b3b560b1608160a3b8b1a8b375b0758173615360727632b860b5607120b07580738753865363526052753270325032))).map Grid.toRows)
private def box30493_9_gram66_run0 : Option (Grid 12) := box30493_9_gram66_run0Rows.map Grid.ofRows
private theorem box30493_9_gram66_run0_eq : (box30493_9_gram65_left.bind (run row30493Orientation.signs 26 0x81baa185a5b3b560b1608160a3b8b1a8b375b0758173615360727632b860b5607120b07580738753865363526052753270325032)) = box30493_9_gram66_run0 := by decide +kernel

private theorem box30493_9_gram66_run : box30493_9_gram65_left.bind (run row30493Orientation.signs 26 0x81baa185a5b3b560b1608160a3b8b1a8b375b0758173615360727632b860b5607120b07580738753865363526052753270325032) = box30493_9_gram66_run0 :=
  box30493_9_gram66_run0_eq

def box30493_9_gram66 : Tree 12 := .close 26 0x81baa185a5b3b560b1608160a3b8b1a8b375b0758173615360727632b860b5607120b07580738753865363526052753270325032
private theorem box30493_9_gram66_checked : box30493_9_gram66.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram65_left = true :=
  Tree.checkToFrom_close_eq box30493_9_gram66_run (by decide +kernel)

private def box30493_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram65_right.bind (run row30493Orientation.signs 32 0x821081baa185b1a4a5b3a1b3b860b560b16081608650b450a3b85497b375b075615360727632b860b5608650b075978380738753635260529532753270325032))).map Grid.toRows)
private def box30493_9_gram67_run0 : Option (Grid 12) := box30493_9_gram67_run0Rows.map Grid.ofRows
private theorem box30493_9_gram67_run0_eq : (box30493_9_gram65_right.bind (run row30493Orientation.signs 32 0x821081baa185b1a4a5b3a1b3b860b560b16081608650b450a3b85497b375b075615360727632b860b5608650b075978380738753635260529532753270325032)) = box30493_9_gram67_run0 := by decide +kernel

private theorem box30493_9_gram67_run : box30493_9_gram65_right.bind (run row30493Orientation.signs 32 0x821081baa185b1a4a5b3a1b3b860b560b16081608650b450a3b85497b375b075615360727632b860b5608650b075978380738753635260529532753270325032) = box30493_9_gram67_run0 :=
  box30493_9_gram67_run0_eq

def box30493_9_gram67 : Tree 12 := .close 32 0x821081baa185b1a4a5b3a1b3b860b560b16081608650b450a3b85497b375b075615360727632b860b5608650b075978380738753635260529532753270325032
private theorem box30493_9_gram67_checked : box30493_9_gram67.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram65_right = true :=
  Tree.checkToFrom_close_eq box30493_9_gram67_run (by decide +kernel)

def box30493_9_gram65 : Tree 12 := .split 0 0x0 2 3 (97911921168780) box30493_9_gram66 box30493_9_gram67
private theorem box30493_9_gram65_checked : box30493_9_gram65.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram63_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram65_run box30493_9_gram65_left_eq box30493_9_gram65_right_eq box30493_9_gram66_checked box30493_9_gram67_checked

def box30493_9_gram63 : Tree 12 := .split 13 0x6410403143926072763242317650872031202153983270325032 3 5 (-98134371221198) box30493_9_gram64 box30493_9_gram65
private theorem box30493_9_gram63_checked : box30493_9_gram63.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram55_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram63_run box30493_9_gram63_left_eq box30493_9_gram63_right_eq box30493_9_gram64_checked box30493_9_gram65_checked

def box30493_9_gram55 : Tree 12 := .split 1 0x9853 2 3 (92938953548322) box30493_9_gram56 box30493_9_gram63
private theorem box30493_9_gram55_checked : box30493_9_gram55.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram47_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram55_run box30493_9_gram55_left_eq box30493_9_gram55_right_eq box30493_9_gram56_checked box30493_9_gram63_checked

def box30493_9_gram47 : Tree 12 := .split 1 0x7032 3 5 (-103889522325758) box30493_9_gram48 box30493_9_gram55
theorem box30493_9_gram47_checked : box30493_9_gram47.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram19_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram47_run box30493_9_gram47_left_eq box30493_9_gram47_right_eq box30493_9_gram48_checked box30493_9_gram55_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
