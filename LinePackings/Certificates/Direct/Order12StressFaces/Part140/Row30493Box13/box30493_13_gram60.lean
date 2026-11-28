module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.Bounds

/-! # Gram checks for row 30493 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram59_left.bind (run row30493Orientation.signs 15 0x506174304310439287626152423140317650312086532153635295325032))).map Grid.toRows)
private def box30493_13_gram60_run0 : Option (Grid 12) := box30493_13_gram60_run0Rows.map Grid.ofRows
private theorem box30493_13_gram60_run0_eq : (box30493_13_gram59_left.bind (run row30493Orientation.signs 15 0x506174304310439287626152423140317650312086532153635295325032)) = box30493_13_gram60_run0 := by decide +kernel

private theorem box30493_13_gram60_run : box30493_13_gram59_left.bind (run row30493Orientation.signs 15 0x506174304310439287626152423140317650312086532153635295325032) = box30493_13_gram60_run0 :=
  box30493_13_gram60_run0_eq

private def box30493_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram60_run0 0 0 2 3 (92871411799793) false).map Grid.toRows)
private def box30493_13_gram60_left : Option (Grid 12) := box30493_13_gram60_leftRows.map Grid.ofRows
private theorem box30493_13_gram60_left_eq : splitChild? row30493Orientation.signs box30493_13_gram60_run0 0 0 2 3 (92871411799793) false = box30493_13_gram60_left := by decide +kernel

private def box30493_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram60_run0 0 0 2 3 (92871411799793) true).map Grid.toRows)
private def box30493_13_gram60_right : Option (Grid 12) := box30493_13_gram60_rightRows.map Grid.ofRows
private theorem box30493_13_gram60_right_eq : splitChild? row30493Orientation.signs box30493_13_gram60_run0 0 0 2 3 (92871411799793) true = box30493_13_gram60_right := by decide +kernel

private def box30493_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram60_left.bind (run row30493Orientation.signs 32 0xb860b560745084ba5497b475b07597317431b860b5608650745054979185b0758173807398538753439275627632957142314031b560745071205497b075815343927562635260527632703250326351423140313120))).map Grid.toRows)
private def box30493_13_gram61_run0 : Option (Grid 12) := box30493_13_gram61_run0Rows.map Grid.ofRows
private theorem box30493_13_gram61_run0_eq : (box30493_13_gram60_left.bind (run row30493Orientation.signs 32 0xb860b560745084ba5497b475b07597317431b860b5608650745054979185b0758173807398538753439275627632957142314031b560745071205497b075815343927562635260527632703250326351423140313120)) = box30493_13_gram61_run0 := by decide +kernel

private def box30493_13_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram61_run0.bind (run row30493Orientation.signs 11 0xb860b560745084ba5497b475b07597317431b860b560))).map Grid.toRows)
private def box30493_13_gram61_run32 : Option (Grid 12) := box30493_13_gram61_run32Rows.map Grid.ofRows
private theorem box30493_13_gram61_run32_eq : (box30493_13_gram61_run0.bind (run row30493Orientation.signs 11 0xb860b560745084ba5497b475b07597317431b860b560)) = box30493_13_gram61_run32 := by decide +kernel

private theorem box30493_13_gram61_run : box30493_13_gram60_left.bind (run row30493Orientation.signs 43 0xb860b560745084ba5497b475b07597317431b860b5608650745054979185b0758173807398538753439275627632957142314031b560745071205497b075815343927562635260527632703250326351423140313120) = box30493_13_gram61_run32 :=
  run_from_eq row30493Orientation.signs 32 11 0xb860b560745084ba5497b475b07597317431b860b5608650745054979185b0758173807398538753439275627632957142314031b560745071205497b075815343927562635260527632703250326351423140313120 box30493_13_gram61_run0_eq (box30493_13_gram61_run32_eq)

private def box30493_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram61_run32 0 0 3 5 (-112656211039788) false).map Grid.toRows)
private def box30493_13_gram61_left : Option (Grid 12) := box30493_13_gram61_leftRows.map Grid.ofRows
private theorem box30493_13_gram61_left_eq : splitChild? row30493Orientation.signs box30493_13_gram61_run32 0 0 3 5 (-112656211039788) false = box30493_13_gram61_left := by decide +kernel

private def box30493_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram61_run32 0 0 3 5 (-112656211039788) true).map Grid.toRows)
private def box30493_13_gram61_right : Option (Grid 12) := box30493_13_gram61_rightRows.map Grid.ofRows
private theorem box30493_13_gram61_right_eq : splitChild? row30493Orientation.signs box30493_13_gram61_run32 0 0 3 5 (-112656211039788) true = box30493_13_gram61_right := by decide +kernel

private def box30493_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram61_left.bind (run row30493Orientation.signs 32 0xb385b365b8a4b5a4a58463525480b560b450845084bab4a85497b5964085b975b475b0753265807395638753745370534392756263526052763270326351973142315021b860b56084507450312084ba549791854085b475b0753265978380739563985387538653745381537153215375626352315260527632953250326351))).map Grid.toRows)
private def box30493_13_gram62_run0 : Option (Grid 12) := box30493_13_gram62_run0Rows.map Grid.ofRows
private theorem box30493_13_gram62_run0_eq : (box30493_13_gram61_left.bind (run row30493Orientation.signs 32 0xb385b365b8a4b5a4a58463525480b560b450845084bab4a85497b5964085b975b475b0753265807395638753745370534392756263526052763270326351973142315021b860b56084507450312084ba549791854085b475b0753265978380739563985387538653745381537153215375626352315260527632953250326351)) = box30493_13_gram62_run0 := by decide +kernel

private def box30493_13_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram62_run0.bind (run row30493Orientation.signs 32 0xb385b365b8a4b5a4a58463525480b560b450845084bab4a85497b5964085b975b475b07532658073956387537453705343927562635260527632703263519731))).map Grid.toRows)
private def box30493_13_gram62_run32 : Option (Grid 12) := box30493_13_gram62_run32Rows.map Grid.ofRows
private theorem box30493_13_gram62_run32_eq : (box30493_13_gram62_run0.bind (run row30493Orientation.signs 32 0xb385b365b8a4b5a4a58463525480b560b450845084bab4a85497b5964085b975b475b07532658073956387537453705343927562635260527632703263519731)) = box30493_13_gram62_run32 := by decide +kernel

private theorem box30493_13_gram62_run : box30493_13_gram61_left.bind (run row30493Orientation.signs 64 0xb385b365b8a4b5a4a58463525480b560b450845084bab4a85497b5964085b975b475b0753265807395638753745370534392756263526052763270326351973142315021b860b56084507450312084ba549791854085b475b0753265978380739563985387538653745381537153215375626352315260527632953250326351) = box30493_13_gram62_run32 :=
  run_from_eq row30493Orientation.signs 32 32 0xb385b365b8a4b5a4a58463525480b560b450845084bab4a85497b5964085b975b475b0753265807395638753745370534392756263526052763270326351973142315021b860b56084507450312084ba549791854085b475b0753265978380739563985387538653745381537153215375626352315260527632953250326351 box30493_13_gram62_run0_eq (box30493_13_gram62_run32_eq)

def box30493_13_gram62 : Tree 12 := .close 64 0xb385b365b8a4b5a4a58463525480b560b450845084bab4a85497b5964085b975b475b0753265807395638753745370534392756263526052763270326351973142315021b860b56084507450312084ba549791854085b475b0753265978380739563985387538653745381537153215375626352315260527632953250326351
private theorem box30493_13_gram62_checked : box30493_13_gram62.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram61_left = true :=
  Tree.checkToFrom_close_eq box30493_13_gram62_run (by decide +kernel)

private def box30493_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram61_right.bind (run row30493Orientation.signs 10 0xa18484bab475b860807387538653745381536352))).map Grid.toRows)
private def box30493_13_gram63_run0 : Option (Grid 12) := box30493_13_gram63_run0Rows.map Grid.ofRows
private theorem box30493_13_gram63_run0_eq : (box30493_13_gram61_right.bind (run row30493Orientation.signs 10 0xa18484bab475b860807387538653745381536352)) = box30493_13_gram63_run0 := by decide +kernel

private theorem box30493_13_gram63_run : box30493_13_gram61_right.bind (run row30493Orientation.signs 10 0xa18484bab475b860807387538653745381536352) = box30493_13_gram63_run0 :=
  box30493_13_gram63_run0_eq

private def box30493_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram63_run0 0 0 2 3 (88215046107117) false).map Grid.toRows)
private def box30493_13_gram63_left : Option (Grid 12) := box30493_13_gram63_leftRows.map Grid.ofRows
private theorem box30493_13_gram63_left_eq : splitChild? row30493Orientation.signs box30493_13_gram63_run0 0 0 2 3 (88215046107117) false = box30493_13_gram63_left := by decide +kernel

private def box30493_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram63_run0 0 0 2 3 (88215046107117) true).map Grid.toRows)
private def box30493_13_gram63_right : Option (Grid 12) := box30493_13_gram63_rightRows.map Grid.ofRows
private theorem box30493_13_gram63_right_eq : splitChild? row30493Orientation.signs box30493_13_gram63_run0 0 0 2 3 (88215046107117) true = box30493_13_gram63_right := by decide +kernel

private def box30493_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram63_left.bind (run row30493Orientation.signs 32 0x821081baa1b8b1a882544253b8a05480b860b160421084bab0a843854085b475b075a061a6b0a6805480b860b5608650745084baa0b84085b475b0758173807387536072756276325471a041b8a0b860b560865074507120b075a184807387537453815343926072756263527632703250326351a041423140313120))).map Grid.toRows)
private def box30493_13_gram64_run0 : Option (Grid 12) := box30493_13_gram64_run0Rows.map Grid.ofRows
private theorem box30493_13_gram64_run0_eq : (box30493_13_gram63_left.bind (run row30493Orientation.signs 32 0x821081baa1b8b1a882544253b8a05480b860b160421084bab0a843854085b475b075a061a6b0a6805480b860b5608650745084baa0b84085b475b0758173807387536072756276325471a041b8a0b860b560865074507120b075a184807387537453815343926072756263527632703250326351a041423140313120)) = box30493_13_gram64_run0 := by decide +kernel

private def box30493_13_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram64_run0.bind (run row30493Orientation.signs 30 0x821081baa1b8b1a882544253b8a05480b860b160421084bab0a843854085b475b075a061a6b0a6805480b860b5608650745084baa0b84085b475b075))).map Grid.toRows)
private def box30493_13_gram64_run32 : Option (Grid 12) := box30493_13_gram64_run32Rows.map Grid.ofRows
private theorem box30493_13_gram64_run32_eq : (box30493_13_gram64_run0.bind (run row30493Orientation.signs 30 0x821081baa1b8b1a882544253b8a05480b860b160421084bab0a843854085b475b075a061a6b0a6805480b860b5608650745084baa0b84085b475b075)) = box30493_13_gram64_run32 := by decide +kernel

private theorem box30493_13_gram64_run : box30493_13_gram63_left.bind (run row30493Orientation.signs 62 0x821081baa1b8b1a882544253b8a05480b860b160421084bab0a843854085b475b075a061a6b0a6805480b860b5608650745084baa0b84085b475b0758173807387536072756276325471a041b8a0b860b560865074507120b075a184807387537453815343926072756263527632703250326351a041423140313120) = box30493_13_gram64_run32 :=
  run_from_eq row30493Orientation.signs 32 30 0x821081baa1b8b1a882544253b8a05480b860b160421084bab0a843854085b475b075a061a6b0a6805480b860b5608650745084baa0b84085b475b0758173807387536072756276325471a041b8a0b860b560865074507120b075a184807387537453815343926072756263527632703250326351a041423140313120 box30493_13_gram64_run0_eq (box30493_13_gram64_run32_eq)

def box30493_13_gram64 : Tree 12 := .close 62 0x821081baa1b8b1a882544253b8a05480b860b160421084bab0a843854085b475b075a061a6b0a6805480b860b5608650745084baa0b84085b475b0758173807387536072756276325471a041b8a0b860b560865074507120b075a184807387537453815343926072756263527632703250326351a041423140313120
private theorem box30493_13_gram64_checked : box30493_13_gram64.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram63_left = true :=
  Tree.checkToFrom_close_eq box30493_13_gram64_run (by decide +kernel)

private def box30493_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram63_right.bind (run row30493Orientation.signs 31 0x81bab1a8a186817387538653815375627632a6b0b8a0a680b860b160865071203120b07580738753215360727562635276327532703250326351a0413120))).map Grid.toRows)
private def box30493_13_gram65_run0 : Option (Grid 12) := box30493_13_gram65_run0Rows.map Grid.ofRows
private theorem box30493_13_gram65_run0_eq : (box30493_13_gram63_right.bind (run row30493Orientation.signs 31 0x81bab1a8a186817387538653815375627632a6b0b8a0a680b860b160865071203120b07580738753215360727562635276327532703250326351a0413120)) = box30493_13_gram65_run0 := by decide +kernel

private theorem box30493_13_gram65_run : box30493_13_gram63_right.bind (run row30493Orientation.signs 31 0x81bab1a8a186817387538653815375627632a6b0b8a0a680b860b160865071203120b07580738753215360727562635276327532703250326351a0413120) = box30493_13_gram65_run0 :=
  box30493_13_gram65_run0_eq

def box30493_13_gram65 : Tree 12 := .close 31 0x81bab1a8a186817387538653815375627632a6b0b8a0a680b860b160865071203120b07580738753215360727562635276327532703250326351a0413120
private theorem box30493_13_gram65_checked : box30493_13_gram65.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram63_right = true :=
  Tree.checkToFrom_close_eq box30493_13_gram65_run (by decide +kernel)

def box30493_13_gram63 : Tree 12 := .split 10 0xa18484bab475b860807387538653745381536352 2 3 (88215046107117) box30493_13_gram64 box30493_13_gram65
private theorem box30493_13_gram63_checked : box30493_13_gram63.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram61_right = true :=
  Tree.checkToFrom_split_eq box30493_13_gram63_run box30493_13_gram63_left_eq box30493_13_gram63_right_eq box30493_13_gram64_checked box30493_13_gram65_checked

def box30493_13_gram61 : Tree 12 := .split 43 0xb860b560745084ba5497b475b07597317431b860b5608650745054979185b0758173807398538753439275627632957142314031b560745071205497b075815343927562635260527632703250326351423140313120 3 5 (-112656211039788) box30493_13_gram62 box30493_13_gram63
private theorem box30493_13_gram61_checked : box30493_13_gram61.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram60_left = true :=
  Tree.checkToFrom_split_eq box30493_13_gram61_run box30493_13_gram61_left_eq box30493_13_gram61_right_eq box30493_13_gram62_checked box30493_13_gram63_checked

private def box30493_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram60_right.bind (run row30493Orientation.signs 2 0x65326351))).map Grid.toRows)
private def box30493_13_gram66_run0 : Option (Grid 12) := box30493_13_gram66_run0Rows.map Grid.ofRows
private theorem box30493_13_gram66_run0_eq : (box30493_13_gram60_right.bind (run row30493Orientation.signs 2 0x65326351)) = box30493_13_gram66_run0 := by decide +kernel

private theorem box30493_13_gram66_run : box30493_13_gram60_right.bind (run row30493Orientation.signs 2 0x65326351) = box30493_13_gram66_run0 :=
  box30493_13_gram66_run0_eq

def box30493_13_gram66 : Tree 12 := .close 2 0x65326351
private theorem box30493_13_gram66_checked : box30493_13_gram66.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram60_right = true :=
  Tree.checkToFrom_close_eq box30493_13_gram66_run (by decide +kernel)

def box30493_13_gram60 : Tree 12 := .split 15 0x506174304310439287626152423140317650312086532153635295325032 2 3 (92871411799793) box30493_13_gram61 box30493_13_gram66
theorem box30493_13_gram60_checked : box30493_13_gram60.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram59_left = true :=
  Tree.checkToFrom_split_eq box30493_13_gram60_run box30493_13_gram60_left_eq box30493_13_gram60_right_eq box30493_13_gram61_checked box30493_13_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
