module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28793Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28793Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28793 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28793_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28793Pattern row28793Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box28793_2_start : Option (Grid 12) := box28793_2_startRows.map Grid.ofRows
private theorem box28793_2_start_eq : (some (angleStart row28793Pattern row28793Cuts (206743370393976, 207482242207841))) = box28793_2_start := by decide +kernel

private def box28793_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28793_2_start.bind (run row28793Orientation.signs 32 0x21303210608461749083b692b0926092b76276423281986192614290213032106174b6927642328192614290213032819261b0512130521032105073328121303210976475a342813281764073407140713021303210))).map Grid.toRows)
private def box28793_2_gram0_run0 : Option (Grid 12) := box28793_2_gram0_run0Rows.map Grid.ofRows
private theorem box28793_2_gram0_run0_eq : (box28793_2_start.bind (run row28793Orientation.signs 32 0x21303210608461749083b692b0926092b76276423281986192614290213032106174b6927642328192614290213032819261b0512130521032105073328121303210976475a342813281764073407140713021303210)) = box28793_2_gram0_run0 := by decide +kernel

private def box28793_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28793_2_gram0_run0.bind (run row28793Orientation.signs 11 0x21303210608461749083b692b0926092b76276423281))).map Grid.toRows)
private def box28793_2_gram0_run32 : Option (Grid 12) := box28793_2_gram0_run32Rows.map Grid.ofRows
private theorem box28793_2_gram0_run32_eq : (box28793_2_gram0_run0.bind (run row28793Orientation.signs 11 0x21303210608461749083b692b0926092b76276423281)) = box28793_2_gram0_run32 := by decide +kernel

private theorem box28793_2_gram0_run : box28793_2_start.bind (run row28793Orientation.signs 43 0x21303210608461749083b692b0926092b76276423281986192614290213032106174b6927642328192614290213032819261b0512130521032105073328121303210976475a342813281764073407140713021303210) = box28793_2_gram0_run32 :=
  run_from_eq row28793Orientation.signs 32 11 0x21303210608461749083b692b0926092b76276423281986192614290213032106174b6927642328192614290213032819261b0512130521032105073328121303210976475a342813281764073407140713021303210 box28793_2_gram0_run0_eq (box28793_2_gram0_run32_eq)

private def box28793_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28793Orientation.signs box28793_2_gram0_run32 0 0 7 11 (5138072072144) false).map Grid.toRows)
private def box28793_2_gram0_left : Option (Grid 12) := box28793_2_gram0_leftRows.map Grid.ofRows
private theorem box28793_2_gram0_left_eq : splitChild? row28793Orientation.signs box28793_2_gram0_run32 0 0 7 11 (5138072072144) false = box28793_2_gram0_left := by decide +kernel

private def box28793_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28793Orientation.signs box28793_2_gram0_run32 0 0 7 11 (5138072072144) true).map Grid.toRows)
private def box28793_2_gram0_right : Option (Grid 12) := box28793_2_gram0_rightRows.map Grid.ofRows
private theorem box28793_2_gram0_right_eq : splitChild? row28793Orientation.signs box28793_2_gram0_run32 0 0 7 11 (5138072072144) true = box28793_2_gram0_right := by decide +kernel

private def box28793_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28793_2_gram0_left.bind (run row28793Orientation.signs 32 0xa9b89261b790b398617490837642ba329861429097406174a28390837642986192614290321061749083764297329861926142902130321061749083764232819861926142902130321061749083a95376423281986192614290213032106174908376423281986192614290213032106174764232819261429021303210))).map Grid.toRows)
private def box28793_2_gram1_run0 : Option (Grid 12) := box28793_2_gram1_run0Rows.map Grid.ofRows
private theorem box28793_2_gram1_run0_eq : (box28793_2_gram0_left.bind (run row28793Orientation.signs 32 0xa9b89261b790b398617490837642ba329861429097406174a28390837642986192614290321061749083764297329861926142902130321061749083764232819861926142902130321061749083a95376423281986192614290213032106174908376423281986192614290213032106174764232819261429021303210)) = box28793_2_gram1_run0 := by decide +kernel

private def box28793_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28793_2_gram1_run0.bind (run row28793Orientation.signs 31 0xa9b89261b790b398617490837642ba329861429097406174a283908376429861926142903210617490837642973298619261429021303210617490837642))).map Grid.toRows)
private def box28793_2_gram1_run32 : Option (Grid 12) := box28793_2_gram1_run32Rows.map Grid.ofRows
private theorem box28793_2_gram1_run32_eq : (box28793_2_gram1_run0.bind (run row28793Orientation.signs 31 0xa9b89261b790b398617490837642ba329861429097406174a283908376429861926142903210617490837642973298619261429021303210617490837642)) = box28793_2_gram1_run32 := by decide +kernel

private theorem box28793_2_gram1_run : box28793_2_gram0_left.bind (run row28793Orientation.signs 63 0xa9b89261b790b398617490837642ba329861429097406174a28390837642986192614290321061749083764297329861926142902130321061749083764232819861926142902130321061749083a95376423281986192614290213032106174908376423281986192614290213032106174764232819261429021303210) = box28793_2_gram1_run32 :=
  run_from_eq row28793Orientation.signs 32 31 0xa9b89261b790b398617490837642ba329861429097406174a28390837642986192614290321061749083764297329861926142902130321061749083764232819861926142902130321061749083a95376423281986192614290213032106174908376423281986192614290213032106174764232819261429021303210 box28793_2_gram1_run0_eq (box28793_2_gram1_run32_eq)

private def box28793_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28793Orientation.signs box28793_2_gram1_run32 0 0 2 5 (29848363093414) false).map Grid.toRows)
private def box28793_2_gram1_left : Option (Grid 12) := box28793_2_gram1_leftRows.map Grid.ofRows
private theorem box28793_2_gram1_left_eq : splitChild? row28793Orientation.signs box28793_2_gram1_run32 0 0 2 5 (29848363093414) false = box28793_2_gram1_left := by decide +kernel

private def box28793_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28793Orientation.signs box28793_2_gram1_run32 0 0 2 5 (29848363093414) true).map Grid.toRows)
private def box28793_2_gram1_right : Option (Grid 12) := box28793_2_gram1_rightRows.map Grid.ofRows
private theorem box28793_2_gram1_right_eq : splitChild? row28793Orientation.signs box28793_2_gram1_run32 0 0 2 5 (29848363093414) true = box28793_2_gram1_right := by decide +kernel

private def box28793_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28793_2_gram1_left.bind (run row28793Orientation.signs 30 0xb750b72070a990a7b097a9b5b7a5b095a095b075a9739573705395b2b7927592a082a972ba325091b7519751b051759052105097b195a25395b25021))).map Grid.toRows)
private def box28793_2_gram2_run0 : Option (Grid 12) := box28793_2_gram2_run0Rows.map Grid.ofRows
private theorem box28793_2_gram2_run0_eq : (box28793_2_gram1_left.bind (run row28793Orientation.signs 30 0xb750b72070a990a7b097a9b5b7a5b095a095b075a9739573705395b2b7927592a082a972ba325091b7519751b051759052105097b195a25395b25021)) = box28793_2_gram2_run0 := by decide +kernel

private theorem box28793_2_gram2_run : box28793_2_gram1_left.bind (run row28793Orientation.signs 30 0xb750b72070a990a7b097a9b5b7a5b095a095b075a9739573705395b2b7927592a082a972ba325091b7519751b051759052105097b195a25395b25021) = box28793_2_gram2_run0 :=
  box28793_2_gram2_run0_eq

def box28793_2_gram2 : Tree 12 := .close 30 0xb750b72070a990a7b097a9b5b7a5b095a095b075a9739573705395b2b7927592a082a972ba325091b7519751b051759052105097b195a25395b25021
private theorem box28793_2_gram2_checked : box28793_2_gram2.checkToFrom row28793Orientation.signs (fun _ => false) box28793_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box28793_2_gram2_run (by decide +kernel)

private def box28793_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28793_2_gram1_right.bind (run row28793Orientation.signs 5 0xb25152b0b192b092b251))).map Grid.toRows)
private def box28793_2_gram3_run0 : Option (Grid 12) := box28793_2_gram3_run0Rows.map Grid.ofRows
private theorem box28793_2_gram3_run0_eq : (box28793_2_gram1_right.bind (run row28793Orientation.signs 5 0xb25152b0b192b092b251)) = box28793_2_gram3_run0 := by decide +kernel

private theorem box28793_2_gram3_run : box28793_2_gram1_right.bind (run row28793Orientation.signs 5 0xb25152b0b192b092b251) = box28793_2_gram3_run0 :=
  box28793_2_gram3_run0_eq

def box28793_2_gram3 : Tree 12 := .close 5 0xb25152b0b192b092b251
private theorem box28793_2_gram3_checked : box28793_2_gram3.checkToFrom row28793Orientation.signs (fun _ => false) box28793_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box28793_2_gram3_run (by decide +kernel)

def box28793_2_gram1 : Tree 12 := .split 63 0xa9b89261b790b398617490837642ba329861429097406174a28390837642986192614290321061749083764297329861926142902130321061749083764232819861926142902130321061749083a95376423281986192614290213032106174908376423281986192614290213032106174764232819261429021303210 2 5 (29848363093414) box28793_2_gram2 box28793_2_gram3
private theorem box28793_2_gram1_checked : box28793_2_gram1.checkToFrom row28793Orientation.signs (fun _ => false) box28793_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box28793_2_gram1_run box28793_2_gram1_left_eq box28793_2_gram1_right_eq box28793_2_gram2_checked box28793_2_gram3_checked

private def box28793_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28793_2_gram0_right.bind (run row28793Orientation.signs 19 0xb097b076608476938493b692b0929472b76297326381926197b076b0b790b670974021303210))).map Grid.toRows)
private def box28793_2_gram4_run0 : Option (Grid 12) := box28793_2_gram4_run0Rows.map Grid.ofRows
private theorem box28793_2_gram4_run0_eq : (box28793_2_gram0_right.bind (run row28793Orientation.signs 19 0xb097b076608476938493b692b0929472b76297326381926197b076b0b790b670974021303210)) = box28793_2_gram4_run0 := by decide +kernel

private theorem box28793_2_gram4_run : box28793_2_gram0_right.bind (run row28793Orientation.signs 19 0xb097b076608476938493b692b0929472b76297326381926197b076b0b790b670974021303210) = box28793_2_gram4_run0 :=
  box28793_2_gram4_run0_eq

def box28793_2_gram4 : Tree 12 := .close 19 0xb097b076608476938493b692b0929472b76297326381926197b076b0b790b670974021303210
private theorem box28793_2_gram4_checked : box28793_2_gram4.checkToFrom row28793Orientation.signs (fun _ => false) box28793_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box28793_2_gram4_run (by decide +kernel)

def box28793_2_gram0 : Tree 12 := .split 43 0x21303210608461749083b692b0926092b76276423281986192614290213032106174b6927642328192614290213032819261b0512130521032105073328121303210976475a342813281764073407140713021303210 7 11 (5138072072144) box28793_2_gram1 box28793_2_gram4
private theorem box28793_2_gram0_checked : box28793_2_gram0.checkToFrom row28793Orientation.signs (fun _ => false) box28793_2_start = true :=
  Tree.checkToFrom_split_eq box28793_2_gram0_run box28793_2_gram0_left_eq box28793_2_gram0_right_eq box28793_2_gram1_checked box28793_2_gram4_checked

def box28793_2 : CoherenceTree 12 := .box box28793_2_gram0

theorem box28793_2_checked : box28793_2.withAngles row28793Pattern row28793Orientation.signs row28793Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28793Pattern) (s := row28793Orientation.signs) (cuts := row28793Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box28793_2_gram0)
    box28793_2_start_eq box28793_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
