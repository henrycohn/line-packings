module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box15.Bounds

/-! # Gram checks for row 30493 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram61_left.bind (run row30493Orientation.signs 32 0x745054974031a680b86074505497b07580738753865374534392756263526052763270325032506163514231745074303120431032659165a054549343928762615276326351423140315021312086537153215363529532))).map Grid.toRows)
private def box30493_15_gram62_run0 : Option (Grid 12) := box30493_15_gram62_run0Rows.map Grid.ofRows
private theorem box30493_15_gram62_run0_eq : (box30493_15_gram61_left.bind (run row30493Orientation.signs 32 0x745054974031a680b86074505497b07580738753865374534392756263526052763270325032506163514231745074303120431032659165a054549343928762615276326351423140315021312086537153215363529532)) = box30493_15_gram62_run0 := by decide +kernel

private def box30493_15_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram62_run0.bind (run row30493Orientation.signs 12 0x745054974031a680b86074505497b0758073875386537453))).map Grid.toRows)
private def box30493_15_gram62_run32 : Option (Grid 12) := box30493_15_gram62_run32Rows.map Grid.ofRows
private theorem box30493_15_gram62_run32_eq : (box30493_15_gram62_run0.bind (run row30493Orientation.signs 12 0x745054974031a680b86074505497b0758073875386537453)) = box30493_15_gram62_run32 := by decide +kernel

private theorem box30493_15_gram62_run : box30493_15_gram61_left.bind (run row30493Orientation.signs 44 0x745054974031a680b86074505497b07580738753865374534392756263526052763270325032506163514231745074303120431032659165a054549343928762615276326351423140315021312086537153215363529532) = box30493_15_gram62_run32 :=
  run_from_eq row30493Orientation.signs 32 12 0x745054974031a680b86074505497b07580738753865374534392756263526052763270325032506163514231745074303120431032659165a054549343928762615276326351423140315021312086537153215363529532 box30493_15_gram62_run0_eq (box30493_15_gram62_run32_eq)

private def box30493_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram62_run32 0 0 2 3 (90613424712098) false).map Grid.toRows)
private def box30493_15_gram62_left : Option (Grid 12) := box30493_15_gram62_leftRows.map Grid.ofRows
private theorem box30493_15_gram62_left_eq : splitChild? row30493Orientation.signs box30493_15_gram62_run32 0 0 2 3 (90613424712098) false = box30493_15_gram62_left := by decide +kernel

private def box30493_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram62_run32 0 0 2 3 (90613424712098) true).map Grid.toRows)
private def box30493_15_gram62_right : Option (Grid 12) := box30493_15_gram62_rightRows.map Grid.ofRows
private theorem box30493_15_gram62_right_eq : splitChild? row30493Orientation.signs box30493_15_gram62_run32 0 0 2 3 (90613424712098) true = box30493_15_gram62_right := by decide +kernel

private def box30493_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram62_left.bind (run row30493Orientation.signs 32 0xa086a163a041a6b0a386a086a163a041a6b0a680a386a086a163a041a6b0a386a086b075a163a041a6b0a386a086a163a041a6b0a386a086a163a041a6b0b560a386a086b075a163a041a6b0b560a160a386a086b075a041a6b0b560a086b075a184a041a6b0b56084baa0b8a085b475b075a584a1845061a0417431b860b5608650745084ba5497b475b075a18481738073875343926072756276325471a3419731743142314031b860b56086507450712084ba5497b475b075807387534392756263526052763270325032635142314031b5603120))).map Grid.toRows)
private def box30493_15_gram63_run0 : Option (Grid 12) := box30493_15_gram63_run0Rows.map Grid.ofRows
private theorem box30493_15_gram63_run0_eq : (box30493_15_gram62_left.bind (run row30493Orientation.signs 32 0xa086a163a041a6b0a386a086a163a041a6b0a680a386a086a163a041a6b0a386a086b075a163a041a6b0a386a086a163a041a6b0a386a086a163a041a6b0b560a386a086b075a163a041a6b0b560a160a386a086b075a041a6b0b560a086b075a184a041a6b0b56084baa0b8a085b475b075a584a1845061a0417431b860b5608650745084ba5497b475b075a18481738073875343926072756276325471a3419731743142314031b860b56086507450712084ba5497b475b075807387534392756263526052763270325032635142314031b5603120)) = box30493_15_gram63_run0 := by decide +kernel

private def box30493_15_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram63_run0.bind (run row30493Orientation.signs 32 0xa086a163a041a6b0a386a086a163a041a6b0a680a386a086a163a041a6b0a386a086b075a163a041a6b0a386a086a163a041a6b0a386a086a163a041a6b0b560a386a086b075a163a041a6b0b560a160a386a086b075a041a6b0b560a086b075a184a041a6b0b56084baa0b8a085b475b075a584a1845061a0417431b860b5608650745084ba5497b475b075a1848173807387534392))).map Grid.toRows)
private def box30493_15_gram63_run32 : Option (Grid 12) := box30493_15_gram63_run32Rows.map Grid.ofRows
private theorem box30493_15_gram63_run32_eq : (box30493_15_gram63_run0.bind (run row30493Orientation.signs 32 0xa086a163a041a6b0a386a086a163a041a6b0a680a386a086a163a041a6b0a386a086b075a163a041a6b0a386a086a163a041a6b0a386a086a163a041a6b0b560a386a086b075a163a041a6b0b560a160a386a086b075a041a6b0b560a086b075a184a041a6b0b56084baa0b8a085b475b075a584a1845061a0417431b860b5608650745084ba5497b475b075a1848173807387534392)) = box30493_15_gram63_run32 := by decide +kernel

private def box30493_15_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram63_run32.bind (run row30493Orientation.signs 32 0xa086a163a041a6b0a386a086a163a041a6b0a680a386a086a163a041a6b0a386a086b075a163a041a6b0a386a086a163a041a6b0a386a086a163a041a6b0b560a386a086b075a163a041a6b0b560a160a386a086b075))).map Grid.toRows)
private def box30493_15_gram63_run64 : Option (Grid 12) := box30493_15_gram63_run64Rows.map Grid.ofRows
private theorem box30493_15_gram63_run64_eq : (box30493_15_gram63_run32.bind (run row30493Orientation.signs 32 0xa086a163a041a6b0a386a086a163a041a6b0a680a386a086a163a041a6b0a386a086b075a163a041a6b0a386a086a163a041a6b0a386a086a163a041a6b0b560a386a086b075a163a041a6b0b560a160a386a086b075)) = box30493_15_gram63_run64 := by decide +kernel

private def box30493_15_gram63_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram63_run64.bind (run row30493Orientation.signs 11 0xa086a163a041a6b0a386a086a163a041a6b0a680a386))).map Grid.toRows)
private def box30493_15_gram63_run96 : Option (Grid 12) := box30493_15_gram63_run96Rows.map Grid.ofRows
private theorem box30493_15_gram63_run96_eq : (box30493_15_gram63_run64.bind (run row30493Orientation.signs 11 0xa086a163a041a6b0a386a086a163a041a6b0a680a386)) = box30493_15_gram63_run96 := by decide +kernel

private theorem box30493_15_gram63_run : box30493_15_gram62_left.bind (run row30493Orientation.signs 107 0xa086a163a041a6b0a386a086a163a041a6b0a680a386a086a163a041a6b0a386a086b075a163a041a6b0a386a086a163a041a6b0a386a086a163a041a6b0b560a386a086b075a163a041a6b0b560a160a386a086b075a041a6b0b560a086b075a184a041a6b0b56084baa0b8a085b475b075a584a1845061a0417431b860b5608650745084ba5497b475b075a18481738073875343926072756276325471a3419731743142314031b860b56086507450712084ba5497b475b075807387534392756263526052763270325032635142314031b5603120) = box30493_15_gram63_run96 :=
  run_from_eq row30493Orientation.signs 32 75 0xa086a163a041a6b0a386a086a163a041a6b0a680a386a086a163a041a6b0a386a086b075a163a041a6b0a386a086a163a041a6b0a386a086a163a041a6b0b560a386a086b075a163a041a6b0b560a160a386a086b075a041a6b0b560a086b075a184a041a6b0b56084baa0b8a085b475b075a584a1845061a0417431b860b5608650745084ba5497b475b075a18481738073875343926072756276325471a3419731743142314031b860b56086507450712084ba5497b475b075807387534392756263526052763270325032635142314031b5603120 box30493_15_gram63_run0_eq (run_from_eq row30493Orientation.signs 32 43 0xa086a163a041a6b0a386a086a163a041a6b0a680a386a086a163a041a6b0a386a086b075a163a041a6b0a386a086a163a041a6b0a386a086a163a041a6b0b560a386a086b075a163a041a6b0b560a160a386a086b075a041a6b0b560a086b075a184a041a6b0b56084baa0b8a085b475b075a584a1845061a0417431b860b5608650745084ba5497b475b075a1848173807387534392 box30493_15_gram63_run32_eq (run_from_eq row30493Orientation.signs 32 11 0xa086a163a041a6b0a386a086a163a041a6b0a680a386a086a163a041a6b0a386a086b075a163a041a6b0a386a086a163a041a6b0a386a086a163a041a6b0b560a386a086b075a163a041a6b0b560a160a386a086b075 box30493_15_gram63_run64_eq (box30493_15_gram63_run96_eq)))

private def box30493_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram63_run96 0 0 3 5 (-114168162123527) false).map Grid.toRows)
private def box30493_15_gram63_left : Option (Grid 12) := box30493_15_gram63_leftRows.map Grid.ofRows
private theorem box30493_15_gram63_left_eq : splitChild? row30493Orientation.signs box30493_15_gram63_run96 0 0 3 5 (-114168162123527) false = box30493_15_gram63_left := by decide +kernel

private def box30493_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram63_run96 0 0 3 5 (-114168162123527) true).map Grid.toRows)
private def box30493_15_gram63_right : Option (Grid 12) := box30493_15_gram63_rightRows.map Grid.ofRows
private theorem box30493_15_gram63_right_eq : splitChild? row30493Orientation.signs box30493_15_gram63_run96 0 0 3 5 (-114168162123527) true = box30493_15_gram63_right := by decide +kernel

private def box30493_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram63_left.bind (run row30493Orientation.signs 1 0x5132))).map Grid.toRows)
private def box30493_15_gram64_run0 : Option (Grid 12) := box30493_15_gram64_run0Rows.map Grid.ofRows
private theorem box30493_15_gram64_run0_eq : (box30493_15_gram63_left.bind (run row30493Orientation.signs 1 0x5132)) = box30493_15_gram64_run0 := by decide +kernel

private theorem box30493_15_gram64_run : box30493_15_gram63_left.bind (run row30493Orientation.signs 1 0x5132) = box30493_15_gram64_run0 :=
  box30493_15_gram64_run0_eq

def box30493_15_gram64 : Tree 12 := .close 1 0x5132
private theorem box30493_15_gram64_checked : box30493_15_gram64.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram63_left = true :=
  Tree.checkToFrom_close_eq box30493_15_gram64_run (by decide +kernel)

private def box30493_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram63_right.bind (run row30493Orientation.signs 32 0x6180861081bab860b160b0a8b075a0615061a6b0b8a0b860b560b0a8a086b07580738753607275627632a041a6b0b860a160a0868073875386536352a041a6b0))).map Grid.toRows)
private def box30493_15_gram65_run0 : Option (Grid 12) := box30493_15_gram65_run0Rows.map Grid.ofRows
private theorem box30493_15_gram65_run0_eq : (box30493_15_gram63_right.bind (run row30493Orientation.signs 32 0x6180861081bab860b160b0a8b075a0615061a6b0b8a0b860b560b0a8a086b07580738753607275627632a041a6b0b860a160a0868073875386536352a041a6b0)) = box30493_15_gram65_run0 := by decide +kernel

private theorem box30493_15_gram65_run : box30493_15_gram63_right.bind (run row30493Orientation.signs 32 0x6180861081bab860b160b0a8b075a0615061a6b0b8a0b860b560b0a8a086b07580738753607275627632a041a6b0b860a160a0868073875386536352a041a6b0) = box30493_15_gram65_run0 :=
  box30493_15_gram65_run0_eq

def box30493_15_gram65 : Tree 12 := .close 32 0x6180861081bab860b160b0a8b075a0615061a6b0b8a0b860b560b0a8a086b07580738753607275627632a041a6b0b860a160a0868073875386536352a041a6b0
private theorem box30493_15_gram65_checked : box30493_15_gram65.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram63_right = true :=
  Tree.checkToFrom_close_eq box30493_15_gram65_run (by decide +kernel)

def box30493_15_gram63 : Tree 12 := .split 107 0xa086a163a041a6b0a386a086a163a041a6b0a680a386a086a163a041a6b0a386a086b075a163a041a6b0a386a086a163a041a6b0a386a086a163a041a6b0b560a386a086b075a163a041a6b0b560a160a386a086b075a041a6b0b560a086b075a184a041a6b0b56084baa0b8a085b475b075a584a1845061a0417431b860b5608650745084ba5497b475b075a18481738073875343926072756276325471a3419731743142314031b860b56086507450712084ba5497b475b075807387534392756263526052763270325032635142314031b5603120 3 5 (-114168162123527) box30493_15_gram64 box30493_15_gram65
private theorem box30493_15_gram63_checked : box30493_15_gram63.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram62_left = true :=
  Tree.checkToFrom_split_eq box30493_15_gram63_run box30493_15_gram63_left_eq box30493_15_gram63_right_eq box30493_15_gram64_checked box30493_15_gram65_checked

private def box30493_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram62_right.bind (run row30493Orientation.signs 1 0x6532))).map Grid.toRows)
private def box30493_15_gram66_run0 : Option (Grid 12) := box30493_15_gram66_run0Rows.map Grid.ofRows
private theorem box30493_15_gram66_run0_eq : (box30493_15_gram62_right.bind (run row30493Orientation.signs 1 0x6532)) = box30493_15_gram66_run0 := by decide +kernel

private theorem box30493_15_gram66_run : box30493_15_gram62_right.bind (run row30493Orientation.signs 1 0x6532) = box30493_15_gram66_run0 :=
  box30493_15_gram66_run0_eq

def box30493_15_gram66 : Tree 12 := .close 1 0x6532
private theorem box30493_15_gram66_checked : box30493_15_gram66.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram62_right = true :=
  Tree.checkToFrom_close_eq box30493_15_gram66_run (by decide +kernel)

def box30493_15_gram62 : Tree 12 := .split 44 0x745054974031a680b86074505497b07580738753865374534392756263526052763270325032506163514231745074303120431032659165a054549343928762615276326351423140315021312086537153215363529532 2 3 (90613424712098) box30493_15_gram63 box30493_15_gram66
theorem box30493_15_gram62_checked : box30493_15_gram62.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram61_left = true :=
  Tree.checkToFrom_split_eq box30493_15_gram62_run box30493_15_gram62_left_eq box30493_15_gram62_right_eq box30493_15_gram63_checked box30493_15_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
