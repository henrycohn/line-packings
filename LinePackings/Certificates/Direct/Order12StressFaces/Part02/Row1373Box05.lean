module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row1373Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row1373Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 1373 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box1373_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row1373Pattern row1373Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box1373_5_start : Option (Grid 12) := box1373_5_startRows.map Grid.ofRows
private theorem box1373_5_start_eq : (some (angleStart row1373Pattern row1373Cuts (205635062673177, 206004498580110))) = box1373_5_start := by decide +kernel

private def box1373_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_start.bind (run row1373Orientation.signs 8 0x4031a865a265826531849143843165a8a195a86591843184843195a865a8a8653184658284313180))).map Grid.toRows)
private def box1373_5_gram0_run0 : Option (Grid 12) := box1373_5_gram0_run0Rows.map Grid.ofRows
private theorem box1373_5_gram0_run0_eq : (box1373_5_start.bind (run row1373Orientation.signs 8 0x4031a865a265826531849143843165a8a195a86591843184843195a865a8a8653184658284313180)) = box1373_5_gram0_run0 := by decide +kernel

private def box1373_5_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram0_run0.bind (run row1373Orientation.signs 8 0x4031a865a265826531849143843165a8a195a86591843184))).map Grid.toRows)
private def box1373_5_gram0_run8 : Option (Grid 12) := box1373_5_gram0_run8Rows.map Grid.ofRows
private theorem box1373_5_gram0_run8_eq : (box1373_5_gram0_run0.bind (run row1373Orientation.signs 8 0x4031a865a265826531849143843165a8a195a86591843184)) = box1373_5_gram0_run8 := by decide +kernel

private def box1373_5_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram0_run8.bind (run row1373Orientation.signs 4 0x4031a865a2658265))).map Grid.toRows)
private def box1373_5_gram0_run16 : Option (Grid 12) := box1373_5_gram0_run16Rows.map Grid.ofRows
private theorem box1373_5_gram0_run16_eq : (box1373_5_gram0_run8.bind (run row1373Orientation.signs 4 0x4031a865a2658265)) = box1373_5_gram0_run16 := by decide +kernel

private theorem box1373_5_gram0_run : box1373_5_start.bind (run row1373Orientation.signs 20 0x4031a865a265826531849143843165a8a195a86591843184843195a865a8a8653184658284313180) = box1373_5_gram0_run16 :=
  run_from_eq row1373Orientation.signs 8 12 0x4031a865a265826531849143843165a8a195a86591843184843195a865a8a8653184658284313180 box1373_5_gram0_run0_eq (run_from_eq row1373Orientation.signs 8 4 0x4031a865a265826531849143843165a8a195a86591843184 box1373_5_gram0_run8_eq (box1373_5_gram0_run16_eq))

private def box1373_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_5_gram0_run16 0 0 0 5 (112494026408898) false).map Grid.toRows)
private def box1373_5_gram0_left : Option (Grid 12) := box1373_5_gram0_leftRows.map Grid.ofRows
private theorem box1373_5_gram0_left_eq : splitChild? row1373Orientation.signs box1373_5_gram0_run16 0 0 0 5 (112494026408898) false = box1373_5_gram0_left := by decide +kernel

private def box1373_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_5_gram0_run16 0 0 0 5 (112494026408898) true).map Grid.toRows)
private def box1373_5_gram0_right : Option (Grid 12) := box1373_5_gram0_rightRows.map Grid.ofRows
private theorem box1373_5_gram0_right_eq : splitChild? row1373Orientation.signs box1373_5_gram0_run16 0 0 0 5 (112494026408898) true = box1373_5_gram0_right := by decide +kernel

private def box1373_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram0_left.bind (run row1373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box1373_5_gram1_run0 : Option (Grid 12) := box1373_5_gram1_run0Rows.map Grid.ofRows
private theorem box1373_5_gram1_run0_eq : (box1373_5_gram0_left.bind (run row1373Orientation.signs 1 0x2150)) = box1373_5_gram1_run0 := by decide +kernel

private theorem box1373_5_gram1_run : box1373_5_gram0_left.bind (run row1373Orientation.signs 1 0x2150) = box1373_5_gram1_run0 :=
  box1373_5_gram1_run0_eq

private def box1373_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_5_gram1_run0 0 0 3 5 (-117370090155076) false).map Grid.toRows)
private def box1373_5_gram1_left : Option (Grid 12) := box1373_5_gram1_leftRows.map Grid.ofRows
private theorem box1373_5_gram1_left_eq : splitChild? row1373Orientation.signs box1373_5_gram1_run0 0 0 3 5 (-117370090155076) false = box1373_5_gram1_left := by decide +kernel

private def box1373_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_5_gram1_run0 0 0 3 5 (-117370090155076) true).map Grid.toRows)
private def box1373_5_gram1_right : Option (Grid 12) := box1373_5_gram1_rightRows.map Grid.ofRows
private theorem box1373_5_gram1_right_eq : splitChild? row1373Orientation.signs box1373_5_gram1_run0 0 0 3 5 (-117370090155076) true = box1373_5_gram1_right := by decide +kernel

private def box1373_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram1_left.bind (run row1373Orientation.signs 8 0x65316120548660535361645164306120a365615360535431))).map Grid.toRows)
private def box1373_5_gram2_run0 : Option (Grid 12) := box1373_5_gram2_run0Rows.map Grid.ofRows
private theorem box1373_5_gram2_run0_eq : (box1373_5_gram1_left.bind (run row1373Orientation.signs 8 0x65316120548660535361645164306120a365615360535431)) = box1373_5_gram2_run0 := by decide +kernel

private def box1373_5_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram2_run0.bind (run row1373Orientation.signs 4 0x6531612054866053))).map Grid.toRows)
private def box1373_5_gram2_run8 : Option (Grid 12) := box1373_5_gram2_run8Rows.map Grid.ofRows
private theorem box1373_5_gram2_run8_eq : (box1373_5_gram2_run0.bind (run row1373Orientation.signs 4 0x6531612054866053)) = box1373_5_gram2_run8 := by decide +kernel

private theorem box1373_5_gram2_run : box1373_5_gram1_left.bind (run row1373Orientation.signs 12 0x65316120548660535361645164306120a365615360535431) = box1373_5_gram2_run8 :=
  run_from_eq row1373Orientation.signs 8 4 0x65316120548660535361645164306120a365615360535431 box1373_5_gram2_run0_eq (box1373_5_gram2_run8_eq)

private def box1373_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_5_gram2_run8 0 0 0 5 (65738790323292) false).map Grid.toRows)
private def box1373_5_gram2_left : Option (Grid 12) := box1373_5_gram2_leftRows.map Grid.ofRows
private theorem box1373_5_gram2_left_eq : splitChild? row1373Orientation.signs box1373_5_gram2_run8 0 0 0 5 (65738790323292) false = box1373_5_gram2_left := by decide +kernel

private def box1373_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_5_gram2_run8 0 0 0 5 (65738790323292) true).map Grid.toRows)
private def box1373_5_gram2_right : Option (Grid 12) := box1373_5_gram2_rightRows.map Grid.ofRows
private theorem box1373_5_gram2_right_eq : splitChild? row1373Orientation.signs box1373_5_gram2_run8 0 0 0 5 (65738790323292) true = box1373_5_gram2_right := by decide +kernel

private def box1373_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram2_left.bind (run row1373Orientation.signs 8 0xa651612061a5a165a174a163605365315021a4507150215061205486a1863175a865a065a17460535021a4507150215065307120a065a063605350212150))).map Grid.toRows)
private def box1373_5_gram3_run0 : Option (Grid 12) := box1373_5_gram3_run0Rows.map Grid.ofRows
private theorem box1373_5_gram3_run0_eq : (box1373_5_gram2_left.bind (run row1373Orientation.signs 8 0xa651612061a5a165a174a163605365315021a4507150215061205486a1863175a865a065a17460535021a4507150215065307120a065a063605350212150)) = box1373_5_gram3_run0 := by decide +kernel

private def box1373_5_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram3_run0.bind (run row1373Orientation.signs 8 0xa651612061a5a165a174a163605365315021a4507150215061205486a1863175a865a065a17460535021a4507150))).map Grid.toRows)
private def box1373_5_gram3_run8 : Option (Grid 12) := box1373_5_gram3_run8Rows.map Grid.ofRows
private theorem box1373_5_gram3_run8_eq : (box1373_5_gram3_run0.bind (run row1373Orientation.signs 8 0xa651612061a5a165a174a163605365315021a4507150215061205486a1863175a865a065a17460535021a4507150)) = box1373_5_gram3_run8 := by decide +kernel

private def box1373_5_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram3_run8.bind (run row1373Orientation.signs 8 0xa651612061a5a165a174a163605365315021a4507150215061205486a186))).map Grid.toRows)
private def box1373_5_gram3_run16 : Option (Grid 12) := box1373_5_gram3_run16Rows.map Grid.ofRows
private theorem box1373_5_gram3_run16_eq : (box1373_5_gram3_run8.bind (run row1373Orientation.signs 8 0xa651612061a5a165a174a163605365315021a4507150215061205486a186)) = box1373_5_gram3_run16 := by decide +kernel

private def box1373_5_gram3_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram3_run16.bind (run row1373Orientation.signs 7 0xa651612061a5a165a174a1636053))).map Grid.toRows)
private def box1373_5_gram3_run24 : Option (Grid 12) := box1373_5_gram3_run24Rows.map Grid.ofRows
private theorem box1373_5_gram3_run24_eq : (box1373_5_gram3_run16.bind (run row1373Orientation.signs 7 0xa651612061a5a165a174a1636053)) = box1373_5_gram3_run24 := by decide +kernel

private theorem box1373_5_gram3_run : box1373_5_gram2_left.bind (run row1373Orientation.signs 31 0xa651612061a5a165a174a163605365315021a4507150215061205486a1863175a865a065a17460535021a4507150215065307120a065a063605350212150) = box1373_5_gram3_run24 :=
  run_from_eq row1373Orientation.signs 8 23 0xa651612061a5a165a174a163605365315021a4507150215061205486a1863175a865a065a17460535021a4507150215065307120a065a063605350212150 box1373_5_gram3_run0_eq (run_from_eq row1373Orientation.signs 8 15 0xa651612061a5a165a174a163605365315021a4507150215061205486a1863175a865a065a17460535021a4507150 box1373_5_gram3_run8_eq (run_from_eq row1373Orientation.signs 8 7 0xa651612061a5a165a174a163605365315021a4507150215061205486a186 box1373_5_gram3_run16_eq (box1373_5_gram3_run24_eq)))

def box1373_5_gram3 : Tree 12 := .close 31 0xa651612061a5a165a174a163605365315021a4507150215061205486a1863175a865a065a17460535021a4507150215065307120a065a063605350212150
private theorem box1373_5_gram3_checked : box1373_5_gram3.checkToFrom row1373Orientation.signs (fun _ => false) box1373_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box1373_5_gram3_run (by decide +kernel)

private def box1373_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram2_right.bind (run row1373Orientation.signs 8 0x654154a664a55461a45164515470541064a740a7a165a065a194a4637643a481a3816451a051653184315431a45064a7a1867685a8653165a065a194875353616531a45076206120a065a0636053))).map Grid.toRows)
private def box1373_5_gram4_run0 : Option (Grid 12) := box1373_5_gram4_run0Rows.map Grid.ofRows
private theorem box1373_5_gram4_run0_eq : (box1373_5_gram2_right.bind (run row1373Orientation.signs 8 0x654154a664a55461a45164515470541064a740a7a165a065a194a4637643a481a3816451a051653184315431a45064a7a1867685a8653165a065a194875353616531a45076206120a065a0636053)) = box1373_5_gram4_run0 := by decide +kernel

private def box1373_5_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram4_run0.bind (run row1373Orientation.signs 8 0x654154a664a55461a45164515470541064a740a7a165a065a194a4637643a481a3816451a051653184315431a45064a7a1867685a8653165a065a1948753))).map Grid.toRows)
private def box1373_5_gram4_run8 : Option (Grid 12) := box1373_5_gram4_run8Rows.map Grid.ofRows
private theorem box1373_5_gram4_run8_eq : (box1373_5_gram4_run0.bind (run row1373Orientation.signs 8 0x654154a664a55461a45164515470541064a740a7a165a065a194a4637643a481a3816451a051653184315431a45064a7a1867685a8653165a065a1948753)) = box1373_5_gram4_run8 := by decide +kernel

private def box1373_5_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram4_run8.bind (run row1373Orientation.signs 8 0x654154a664a55461a45164515470541064a740a7a165a065a194a4637643a481a3816451a051653184315431a450))).map Grid.toRows)
private def box1373_5_gram4_run16 : Option (Grid 12) := box1373_5_gram4_run16Rows.map Grid.ofRows
private theorem box1373_5_gram4_run16_eq : (box1373_5_gram4_run8.bind (run row1373Orientation.signs 8 0x654154a664a55461a45164515470541064a740a7a165a065a194a4637643a481a3816451a051653184315431a450)) = box1373_5_gram4_run16 := by decide +kernel

private def box1373_5_gram4_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram4_run16.bind (run row1373Orientation.signs 8 0x654154a664a55461a45164515470541064a740a7a165a065a194a4637643))).map Grid.toRows)
private def box1373_5_gram4_run24 : Option (Grid 12) := box1373_5_gram4_run24Rows.map Grid.ofRows
private theorem box1373_5_gram4_run24_eq : (box1373_5_gram4_run16.bind (run row1373Orientation.signs 8 0x654154a664a55461a45164515470541064a740a7a165a065a194a4637643)) = box1373_5_gram4_run24 := by decide +kernel

private def box1373_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram4_run24.bind (run row1373Orientation.signs 7 0x654154a664a55461a45164515470))).map Grid.toRows)
private def box1373_5_gram4_run32 : Option (Grid 12) := box1373_5_gram4_run32Rows.map Grid.ofRows
private theorem box1373_5_gram4_run32_eq : (box1373_5_gram4_run24.bind (run row1373Orientation.signs 7 0x654154a664a55461a45164515470)) = box1373_5_gram4_run32 := by decide +kernel

private theorem box1373_5_gram4_run : box1373_5_gram2_right.bind (run row1373Orientation.signs 39 0x654154a664a55461a45164515470541064a740a7a165a065a194a4637643a481a3816451a051653184315431a45064a7a1867685a8653165a065a194875353616531a45076206120a065a0636053) = box1373_5_gram4_run32 :=
  run_from_eq row1373Orientation.signs 8 31 0x654154a664a55461a45164515470541064a740a7a165a065a194a4637643a481a3816451a051653184315431a45064a7a1867685a8653165a065a194875353616531a45076206120a065a0636053 box1373_5_gram4_run0_eq (run_from_eq row1373Orientation.signs 8 23 0x654154a664a55461a45164515470541064a740a7a165a065a194a4637643a481a3816451a051653184315431a45064a7a1867685a8653165a065a1948753 box1373_5_gram4_run8_eq (run_from_eq row1373Orientation.signs 8 15 0x654154a664a55461a45164515470541064a740a7a165a065a194a4637643a481a3816451a051653184315431a450 box1373_5_gram4_run16_eq (run_from_eq row1373Orientation.signs 8 7 0x654154a664a55461a45164515470541064a740a7a165a065a194a4637643 box1373_5_gram4_run24_eq (box1373_5_gram4_run32_eq))))

def box1373_5_gram4 : Tree 12 := .close 39 0x654154a664a55461a45164515470541064a740a7a165a065a194a4637643a481a3816451a051653184315431a45064a7a1867685a8653165a065a194875353616531a45076206120a065a0636053
private theorem box1373_5_gram4_checked : box1373_5_gram4.checkToFrom row1373Orientation.signs (fun _ => false) box1373_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box1373_5_gram4_run (by decide +kernel)

def box1373_5_gram2 : Tree 12 := .split 12 0x65316120548660535361645164306120a365615360535431 0 5 (65738790323292) box1373_5_gram3 box1373_5_gram4
private theorem box1373_5_gram2_checked : box1373_5_gram2.checkToFrom row1373Orientation.signs (fun _ => false) box1373_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box1373_5_gram2_run box1373_5_gram2_left_eq box1373_5_gram2_right_eq box1373_5_gram3_checked box1373_5_gram4_checked

private def box1373_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram1_right.bind (run row1373Orientation.signs 7 0x8753a453a385a375538454835473))).map Grid.toRows)
private def box1373_5_gram5_run0 : Option (Grid 12) := box1373_5_gram5_run0Rows.map Grid.ofRows
private theorem box1373_5_gram5_run0_eq : (box1373_5_gram1_right.bind (run row1373Orientation.signs 7 0x8753a453a385a375538454835473)) = box1373_5_gram5_run0 := by decide +kernel

private theorem box1373_5_gram5_run : box1373_5_gram1_right.bind (run row1373Orientation.signs 7 0x8753a453a385a375538454835473) = box1373_5_gram5_run0 :=
  box1373_5_gram5_run0_eq

private def box1373_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_5_gram5_run0 0 0 0 5 (65738790323292) false).map Grid.toRows)
private def box1373_5_gram5_left : Option (Grid 12) := box1373_5_gram5_leftRows.map Grid.ofRows
private theorem box1373_5_gram5_left_eq : splitChild? row1373Orientation.signs box1373_5_gram5_run0 0 0 0 5 (65738790323292) false = box1373_5_gram5_left := by decide +kernel

private def box1373_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_5_gram5_run0 0 0 0 5 (65738790323292) true).map Grid.toRows)
private def box1373_5_gram5_right : Option (Grid 12) := box1373_5_gram5_rightRows.map Grid.ofRows
private theorem box1373_5_gram5_right_eq : splitChild? row1373Orientation.signs box1373_5_gram5_run0 0 0 0 5 (65738790323292) true = box1373_5_gram5_right := by decide +kernel

private def box1373_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram5_left.bind (run row1373Orientation.signs 8 0xa062605265a1a251a051a150612060a7a174a062a281a051a450541076a840a7a18682a58175a174a054a062a2815470a4506120541040a7a174a05450215470a4507150215040a7a062a052a28150215470215040a782a58175a174a062a0526032a281502171502150321082a58175a174a182a281502171502150a1858175a17450217150215050212150712050212150))).map Grid.toRows)
private def box1373_5_gram6_run0 : Option (Grid 12) := box1373_5_gram6_run0Rows.map Grid.ofRows
private theorem box1373_5_gram6_run0_eq : (box1373_5_gram5_left.bind (run row1373Orientation.signs 8 0xa062605265a1a251a051a150612060a7a174a062a281a051a450541076a840a7a18682a58175a174a054a062a2815470a4506120541040a7a174a05450215470a4507150215040a7a062a052a28150215470215040a782a58175a174a062a0526032a281502171502150321082a58175a174a182a281502171502150a1858175a17450217150215050212150712050212150)) = box1373_5_gram6_run0 := by decide +kernel

private def box1373_5_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram6_run0.bind (run row1373Orientation.signs 8 0xa062605265a1a251a051a150612060a7a174a062a281a051a450541076a840a7a18682a58175a174a054a062a2815470a4506120541040a7a174a05450215470a4507150215040a7a062a052a28150215470215040a782a58175a174a062a0526032a281502171502150321082a58175a174a182a281502171502150a1858175a174))).map Grid.toRows)
private def box1373_5_gram6_run8 : Option (Grid 12) := box1373_5_gram6_run8Rows.map Grid.ofRows
private theorem box1373_5_gram6_run8_eq : (box1373_5_gram6_run0.bind (run row1373Orientation.signs 8 0xa062605265a1a251a051a150612060a7a174a062a281a051a450541076a840a7a18682a58175a174a054a062a2815470a4506120541040a7a174a05450215470a4507150215040a7a062a052a28150215470215040a782a58175a174a062a0526032a281502171502150321082a58175a174a182a281502171502150a1858175a174)) = box1373_5_gram6_run8 := by decide +kernel

private def box1373_5_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram6_run8.bind (run row1373Orientation.signs 8 0xa062605265a1a251a051a150612060a7a174a062a281a051a450541076a840a7a18682a58175a174a054a062a2815470a4506120541040a7a174a05450215470a4507150215040a7a062a052a28150215470215040a782a58175a174a062a0526032a281502171502150321082a58175a174))).map Grid.toRows)
private def box1373_5_gram6_run16 : Option (Grid 12) := box1373_5_gram6_run16Rows.map Grid.ofRows
private theorem box1373_5_gram6_run16_eq : (box1373_5_gram6_run8.bind (run row1373Orientation.signs 8 0xa062605265a1a251a051a150612060a7a174a062a281a051a450541076a840a7a18682a58175a174a054a062a2815470a4506120541040a7a174a05450215470a4507150215040a7a062a052a28150215470215040a782a58175a174a062a0526032a281502171502150321082a58175a174)) = box1373_5_gram6_run16 := by decide +kernel

private def box1373_5_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram6_run16.bind (run row1373Orientation.signs 8 0xa062605265a1a251a051a150612060a7a174a062a281a051a450541076a840a7a18682a58175a174a054a062a2815470a4506120541040a7a174a05450215470a4507150215040a7a062a052a28150215470215040a782a58175a174a062a0526032))).map Grid.toRows)
private def box1373_5_gram6_run24 : Option (Grid 12) := box1373_5_gram6_run24Rows.map Grid.ofRows
private theorem box1373_5_gram6_run24_eq : (box1373_5_gram6_run16.bind (run row1373Orientation.signs 8 0xa062605265a1a251a051a150612060a7a174a062a281a051a450541076a840a7a18682a58175a174a054a062a2815470a4506120541040a7a174a05450215470a4507150215040a7a062a052a28150215470215040a782a58175a174a062a0526032)) = box1373_5_gram6_run24 := by decide +kernel

private def box1373_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram6_run24.bind (run row1373Orientation.signs 8 0xa062605265a1a251a051a150612060a7a174a062a281a051a450541076a840a7a18682a58175a174a054a062a2815470a4506120541040a7a174a05450215470a4507150215040a7a062a052a28150215470))).map Grid.toRows)
private def box1373_5_gram6_run32 : Option (Grid 12) := box1373_5_gram6_run32Rows.map Grid.ofRows
private theorem box1373_5_gram6_run32_eq : (box1373_5_gram6_run24.bind (run row1373Orientation.signs 8 0xa062605265a1a251a051a150612060a7a174a062a281a051a450541076a840a7a18682a58175a174a054a062a2815470a4506120541040a7a174a05450215470a4507150215040a7a062a052a28150215470)) = box1373_5_gram6_run32 := by decide +kernel

private def box1373_5_gram6_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram6_run32.bind (run row1373Orientation.signs 8 0xa062605265a1a251a051a150612060a7a174a062a281a051a450541076a840a7a18682a58175a174a054a062a2815470a4506120541040a7a174a05450215470a450))).map Grid.toRows)
private def box1373_5_gram6_run40 : Option (Grid 12) := box1373_5_gram6_run40Rows.map Grid.ofRows
private theorem box1373_5_gram6_run40_eq : (box1373_5_gram6_run32.bind (run row1373Orientation.signs 8 0xa062605265a1a251a051a150612060a7a174a062a281a051a450541076a840a7a18682a58175a174a054a062a2815470a4506120541040a7a174a05450215470a450)) = box1373_5_gram6_run40 := by decide +kernel

private def box1373_5_gram6_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram6_run40.bind (run row1373Orientation.signs 8 0xa062605265a1a251a051a150612060a7a174a062a281a051a450541076a840a7a18682a58175a174a054a062a2815470a450))).map Grid.toRows)
private def box1373_5_gram6_run48 : Option (Grid 12) := box1373_5_gram6_run48Rows.map Grid.ofRows
private theorem box1373_5_gram6_run48_eq : (box1373_5_gram6_run40.bind (run row1373Orientation.signs 8 0xa062605265a1a251a051a150612060a7a174a062a281a051a450541076a840a7a18682a58175a174a054a062a2815470a450)) = box1373_5_gram6_run48 := by decide +kernel

private def box1373_5_gram6_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram6_run48.bind (run row1373Orientation.signs 8 0xa062605265a1a251a051a150612060a7a174a062a281a051a450541076a840a7a186))).map Grid.toRows)
private def box1373_5_gram6_run56 : Option (Grid 12) := box1373_5_gram6_run56Rows.map Grid.ofRows
private theorem box1373_5_gram6_run56_eq : (box1373_5_gram6_run48.bind (run row1373Orientation.signs 8 0xa062605265a1a251a051a150612060a7a174a062a281a051a450541076a840a7a186)) = box1373_5_gram6_run56 := by decide +kernel

private def box1373_5_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram6_run56.bind (run row1373Orientation.signs 8 0xa062605265a1a251a051a150612060a7a174))).map Grid.toRows)
private def box1373_5_gram6_run64 : Option (Grid 12) := box1373_5_gram6_run64Rows.map Grid.ofRows
private theorem box1373_5_gram6_run64_eq : (box1373_5_gram6_run56.bind (run row1373Orientation.signs 8 0xa062605265a1a251a051a150612060a7a174)) = box1373_5_gram6_run64 := by decide +kernel

private def box1373_5_gram6_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram6_run64.bind (run row1373Orientation.signs 1 0xa062))).map Grid.toRows)
private def box1373_5_gram6_run72 : Option (Grid 12) := box1373_5_gram6_run72Rows.map Grid.ofRows
private theorem box1373_5_gram6_run72_eq : (box1373_5_gram6_run64.bind (run row1373Orientation.signs 1 0xa062)) = box1373_5_gram6_run72 := by decide +kernel

private theorem box1373_5_gram6_run : box1373_5_gram5_left.bind (run row1373Orientation.signs 73 0xa062605265a1a251a051a150612060a7a174a062a281a051a450541076a840a7a18682a58175a174a054a062a2815470a4506120541040a7a174a05450215470a4507150215040a7a062a052a28150215470215040a782a58175a174a062a0526032a281502171502150321082a58175a174a182a281502171502150a1858175a17450217150215050212150712050212150) = box1373_5_gram6_run72 :=
  run_from_eq row1373Orientation.signs 8 65 0xa062605265a1a251a051a150612060a7a174a062a281a051a450541076a840a7a18682a58175a174a054a062a2815470a4506120541040a7a174a05450215470a4507150215040a7a062a052a28150215470215040a782a58175a174a062a0526032a281502171502150321082a58175a174a182a281502171502150a1858175a17450217150215050212150712050212150 box1373_5_gram6_run0_eq (run_from_eq row1373Orientation.signs 8 57 0xa062605265a1a251a051a150612060a7a174a062a281a051a450541076a840a7a18682a58175a174a054a062a2815470a4506120541040a7a174a05450215470a4507150215040a7a062a052a28150215470215040a782a58175a174a062a0526032a281502171502150321082a58175a174a182a281502171502150a1858175a174 box1373_5_gram6_run8_eq (run_from_eq row1373Orientation.signs 8 49 0xa062605265a1a251a051a150612060a7a174a062a281a051a450541076a840a7a18682a58175a174a054a062a2815470a4506120541040a7a174a05450215470a4507150215040a7a062a052a28150215470215040a782a58175a174a062a0526032a281502171502150321082a58175a174 box1373_5_gram6_run16_eq (run_from_eq row1373Orientation.signs 8 41 0xa062605265a1a251a051a150612060a7a174a062a281a051a450541076a840a7a18682a58175a174a054a062a2815470a4506120541040a7a174a05450215470a4507150215040a7a062a052a28150215470215040a782a58175a174a062a0526032 box1373_5_gram6_run24_eq (run_from_eq row1373Orientation.signs 8 33 0xa062605265a1a251a051a150612060a7a174a062a281a051a450541076a840a7a18682a58175a174a054a062a2815470a4506120541040a7a174a05450215470a4507150215040a7a062a052a28150215470 box1373_5_gram6_run32_eq (run_from_eq row1373Orientation.signs 8 25 0xa062605265a1a251a051a150612060a7a174a062a281a051a450541076a840a7a18682a58175a174a054a062a2815470a4506120541040a7a174a05450215470a450 box1373_5_gram6_run40_eq (run_from_eq row1373Orientation.signs 8 17 0xa062605265a1a251a051a150612060a7a174a062a281a051a450541076a840a7a18682a58175a174a054a062a2815470a450 box1373_5_gram6_run48_eq (run_from_eq row1373Orientation.signs 8 9 0xa062605265a1a251a051a150612060a7a174a062a281a051a450541076a840a7a186 box1373_5_gram6_run56_eq (run_from_eq row1373Orientation.signs 8 1 0xa062605265a1a251a051a150612060a7a174 box1373_5_gram6_run64_eq (box1373_5_gram6_run72_eq)))))))))

def box1373_5_gram6 : Tree 12 := .close 73 0xa062605265a1a251a051a150612060a7a174a062a281a051a450541076a840a7a18682a58175a174a054a062a2815470a4506120541040a7a174a05450215470a4507150215040a7a062a052a28150215470215040a782a58175a174a062a0526032a281502171502150321082a58175a174a182a281502171502150a1858175a17450217150215050212150712050212150
private theorem box1373_5_gram6_checked : box1373_5_gram6.checkToFrom row1373Orientation.signs (fun _ => false) box1373_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box1373_5_gram6_run (by decide +kernel)

private theorem box1373_5_gram7_run : box1373_5_gram5_right.bind (run row1373Orientation.signs 0 0x0) = box1373_5_gram5_right :=
  run_from_zero row1373Orientation.signs 0 box1373_5_gram5_right

private def box1373_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_5_gram5_right 0 0 3 5 (-76116485673726) false).map Grid.toRows)
private def box1373_5_gram7_left : Option (Grid 12) := box1373_5_gram7_leftRows.map Grid.ofRows
private theorem box1373_5_gram7_left_eq : splitChild? row1373Orientation.signs box1373_5_gram5_right 0 0 3 5 (-76116485673726) false = box1373_5_gram7_left := by decide +kernel

private def box1373_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_5_gram5_right 0 0 3 5 (-76116485673726) true).map Grid.toRows)
private def box1373_5_gram7_right : Option (Grid 12) := box1373_5_gram7_rightRows.map Grid.ofRows
private theorem box1373_5_gram7_right_eq : splitChild? row1373Orientation.signs box1373_5_gram5_right 0 0 3 5 (-76116485673726) true = box1373_5_gram7_right := by decide +kernel

private def box1373_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram7_left.bind (run row1373Orientation.signs 7 0x4063643064a776a88753a4536053))).map Grid.toRows)
private def box1373_5_gram8_run0 : Option (Grid 12) := box1373_5_gram8_run0Rows.map Grid.ofRows
private theorem box1373_5_gram8_run0_eq : (box1373_5_gram7_left.bind (run row1373Orientation.signs 7 0x4063643064a776a88753a4536053)) = box1373_5_gram8_run0 := by decide +kernel

private theorem box1373_5_gram8_run : box1373_5_gram7_left.bind (run row1373Orientation.signs 7 0x4063643064a776a88753a4536053) = box1373_5_gram8_run0 :=
  box1373_5_gram8_run0_eq

private def box1373_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_5_gram8_run0 0 0 0 5 (89116408366095) false).map Grid.toRows)
private def box1373_5_gram8_left : Option (Grid 12) := box1373_5_gram8_leftRows.map Grid.ofRows
private theorem box1373_5_gram8_left_eq : splitChild? row1373Orientation.signs box1373_5_gram8_run0 0 0 0 5 (89116408366095) false = box1373_5_gram8_left := by decide +kernel

private def box1373_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_5_gram8_run0 0 0 0 5 (89116408366095) true).map Grid.toRows)
private def box1373_5_gram8_right : Option (Grid 12) := box1373_5_gram8_rightRows.map Grid.ofRows
private theorem box1373_5_gram8_right_eq : splitChild? row1373Orientation.signs box1373_5_gram8_run0 0 0 0 5 (89116408366095) true = box1373_5_gram8_right := by decide +kernel

private def box1373_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram8_left.bind (run row1373Orientation.signs 4 0x71507120a0752150))).map Grid.toRows)
private def box1373_5_gram9_run0 : Option (Grid 12) := box1373_5_gram9_run0Rows.map Grid.ofRows
private theorem box1373_5_gram9_run0_eq : (box1373_5_gram8_left.bind (run row1373Orientation.signs 4 0x71507120a0752150)) = box1373_5_gram9_run0 := by decide +kernel

private theorem box1373_5_gram9_run : box1373_5_gram8_left.bind (run row1373Orientation.signs 4 0x71507120a0752150) = box1373_5_gram9_run0 :=
  box1373_5_gram9_run0_eq

private def box1373_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_5_gram9_run0 0 0 3 5 (-96743287914401) false).map Grid.toRows)
private def box1373_5_gram9_left : Option (Grid 12) := box1373_5_gram9_leftRows.map Grid.ofRows
private theorem box1373_5_gram9_left_eq : splitChild? row1373Orientation.signs box1373_5_gram9_run0 0 0 3 5 (-96743287914401) false = box1373_5_gram9_left := by decide +kernel

private def box1373_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_5_gram9_run0 0 0 3 5 (-96743287914401) true).map Grid.toRows)
private def box1373_5_gram9_right : Option (Grid 12) := box1373_5_gram9_rightRows.map Grid.ofRows
private theorem box1373_5_gram9_right_eq : splitChild? row1373Orientation.signs box1373_5_gram9_run0 0 0 3 5 (-96743287914401) true = box1373_5_gram9_right := by decide +kernel

private def box1373_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram9_left.bind (run row1373Orientation.signs 8 0x605265a165a0a150612060a7a08680a58075a8658673a062a281a8616520612076a861a860a782a5a1747183a062a861a251a051a1868175a17471838673612076a8a48781753175875376536053))).map Grid.toRows)
private def box1373_5_gram10_run0 : Option (Grid 12) := box1373_5_gram10_run0Rows.map Grid.ofRows
private theorem box1373_5_gram10_run0_eq : (box1373_5_gram9_left.bind (run row1373Orientation.signs 8 0x605265a165a0a150612060a7a08680a58075a8658673a062a281a8616520612076a861a860a782a5a1747183a062a861a251a051a1868175a17471838673612076a8a48781753175875376536053)) = box1373_5_gram10_run0 := by decide +kernel

private def box1373_5_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram10_run0.bind (run row1373Orientation.signs 8 0x605265a165a0a150612060a7a08680a58075a8658673a062a281a8616520612076a861a860a782a5a1747183a062a861a251a051a1868175a17471838673))).map Grid.toRows)
private def box1373_5_gram10_run8 : Option (Grid 12) := box1373_5_gram10_run8Rows.map Grid.ofRows
private theorem box1373_5_gram10_run8_eq : (box1373_5_gram10_run0.bind (run row1373Orientation.signs 8 0x605265a165a0a150612060a7a08680a58075a8658673a062a281a8616520612076a861a860a782a5a1747183a062a861a251a051a1868175a17471838673)) = box1373_5_gram10_run8 := by decide +kernel

private def box1373_5_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram10_run8.bind (run row1373Orientation.signs 8 0x605265a165a0a150612060a7a08680a58075a8658673a062a281a8616520612076a861a860a782a5a1747183a062))).map Grid.toRows)
private def box1373_5_gram10_run16 : Option (Grid 12) := box1373_5_gram10_run16Rows.map Grid.ofRows
private theorem box1373_5_gram10_run16_eq : (box1373_5_gram10_run8.bind (run row1373Orientation.signs 8 0x605265a165a0a150612060a7a08680a58075a8658673a062a281a8616520612076a861a860a782a5a1747183a062)) = box1373_5_gram10_run16 := by decide +kernel

private def box1373_5_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram10_run16.bind (run row1373Orientation.signs 8 0x605265a165a0a150612060a7a08680a58075a8658673a062a281a8616520))).map Grid.toRows)
private def box1373_5_gram10_run24 : Option (Grid 12) := box1373_5_gram10_run24Rows.map Grid.ofRows
private theorem box1373_5_gram10_run24_eq : (box1373_5_gram10_run16.bind (run row1373Orientation.signs 8 0x605265a165a0a150612060a7a08680a58075a8658673a062a281a8616520)) = box1373_5_gram10_run24 := by decide +kernel

private def box1373_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram10_run24.bind (run row1373Orientation.signs 7 0x605265a165a0a150612060a7a086))).map Grid.toRows)
private def box1373_5_gram10_run32 : Option (Grid 12) := box1373_5_gram10_run32Rows.map Grid.ofRows
private theorem box1373_5_gram10_run32_eq : (box1373_5_gram10_run24.bind (run row1373Orientation.signs 7 0x605265a165a0a150612060a7a086)) = box1373_5_gram10_run32 := by decide +kernel

private theorem box1373_5_gram10_run : box1373_5_gram9_left.bind (run row1373Orientation.signs 39 0x605265a165a0a150612060a7a08680a58075a8658673a062a281a8616520612076a861a860a782a5a1747183a062a861a251a051a1868175a17471838673612076a8a48781753175875376536053) = box1373_5_gram10_run32 :=
  run_from_eq row1373Orientation.signs 8 31 0x605265a165a0a150612060a7a08680a58075a8658673a062a281a8616520612076a861a860a782a5a1747183a062a861a251a051a1868175a17471838673612076a8a48781753175875376536053 box1373_5_gram10_run0_eq (run_from_eq row1373Orientation.signs 8 23 0x605265a165a0a150612060a7a08680a58075a8658673a062a281a8616520612076a861a860a782a5a1747183a062a861a251a051a1868175a17471838673 box1373_5_gram10_run8_eq (run_from_eq row1373Orientation.signs 8 15 0x605265a165a0a150612060a7a08680a58075a8658673a062a281a8616520612076a861a860a782a5a1747183a062 box1373_5_gram10_run16_eq (run_from_eq row1373Orientation.signs 8 7 0x605265a165a0a150612060a7a08680a58075a8658673a062a281a8616520 box1373_5_gram10_run24_eq (box1373_5_gram10_run32_eq))))

def box1373_5_gram10 : Tree 12 := .close 39 0x605265a165a0a150612060a7a08680a58075a8658673a062a281a8616520612076a861a860a782a5a1747183a062a861a251a051a1868175a17471838673612076a8a48781753175875376536053
private theorem box1373_5_gram10_checked : box1373_5_gram10.checkToFrom row1373Orientation.signs (fun _ => false) box1373_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box1373_5_gram10_run (by decide +kernel)

private def box1373_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram9_right.bind (run row1373Orientation.signs 2 0xa4878753))).map Grid.toRows)
private def box1373_5_gram11_run0 : Option (Grid 12) := box1373_5_gram11_run0Rows.map Grid.ofRows
private theorem box1373_5_gram11_run0_eq : (box1373_5_gram9_right.bind (run row1373Orientation.signs 2 0xa4878753)) = box1373_5_gram11_run0 := by decide +kernel

private theorem box1373_5_gram11_run : box1373_5_gram9_right.bind (run row1373Orientation.signs 2 0xa4878753) = box1373_5_gram11_run0 :=
  box1373_5_gram11_run0_eq

def box1373_5_gram11 : Tree 12 := .close 2 0xa4878753
private theorem box1373_5_gram11_checked : box1373_5_gram11.checkToFrom row1373Orientation.signs (fun _ => false) box1373_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box1373_5_gram11_run (by decide +kernel)

def box1373_5_gram9 : Tree 12 := .split 4 0x71507120a0752150 3 5 (-96743287914401) box1373_5_gram10 box1373_5_gram11
private theorem box1373_5_gram9_checked : box1373_5_gram9.checkToFrom row1373Orientation.signs (fun _ => false) box1373_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box1373_5_gram9_run box1373_5_gram9_left_eq box1373_5_gram9_right_eq box1373_5_gram10_checked box1373_5_gram11_checked

private def box1373_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram8_right.bind (run row1373Orientation.signs 8 0x50a660a5a065a074a054a0634051547065205410406360434051547064304063605340515470))).map Grid.toRows)
private def box1373_5_gram12_run0 : Option (Grid 12) := box1373_5_gram12_run0Rows.map Grid.ofRows
private theorem box1373_5_gram12_run0_eq : (box1373_5_gram8_right.bind (run row1373Orientation.signs 8 0x50a660a5a065a074a054a0634051547065205410406360434051547064304063605340515470)) = box1373_5_gram12_run0 := by decide +kernel

private def box1373_5_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram12_run0.bind (run row1373Orientation.signs 8 0x50a660a5a065a074a054a06340515470652054104063))).map Grid.toRows)
private def box1373_5_gram12_run8 : Option (Grid 12) := box1373_5_gram12_run8Rows.map Grid.ofRows
private theorem box1373_5_gram12_run8_eq : (box1373_5_gram12_run0.bind (run row1373Orientation.signs 8 0x50a660a5a065a074a054a06340515470652054104063)) = box1373_5_gram12_run8 := by decide +kernel

private def box1373_5_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram12_run8.bind (run row1373Orientation.signs 3 0x50a660a5a065))).map Grid.toRows)
private def box1373_5_gram12_run16 : Option (Grid 12) := box1373_5_gram12_run16Rows.map Grid.ofRows
private theorem box1373_5_gram12_run16_eq : (box1373_5_gram12_run8.bind (run row1373Orientation.signs 3 0x50a660a5a065)) = box1373_5_gram12_run16 := by decide +kernel

private theorem box1373_5_gram12_run : box1373_5_gram8_right.bind (run row1373Orientation.signs 19 0x50a660a5a065a074a054a0634051547065205410406360434051547064304063605340515470) = box1373_5_gram12_run16 :=
  run_from_eq row1373Orientation.signs 8 11 0x50a660a5a065a074a054a0634051547065205410406360434051547064304063605340515470 box1373_5_gram12_run0_eq (run_from_eq row1373Orientation.signs 8 3 0x50a660a5a065a074a054a06340515470652054104063 box1373_5_gram12_run8_eq (box1373_5_gram12_run16_eq))

def box1373_5_gram12 : Tree 12 := .close 19 0x50a660a5a065a074a054a0634051547065205410406360434051547064304063605340515470
private theorem box1373_5_gram12_checked : box1373_5_gram12.checkToFrom row1373Orientation.signs (fun _ => false) box1373_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box1373_5_gram12_run (by decide +kernel)

def box1373_5_gram8 : Tree 12 := .split 7 0x4063643064a776a88753a4536053 0 5 (89116408366095) box1373_5_gram9 box1373_5_gram12
private theorem box1373_5_gram8_checked : box1373_5_gram8.checkToFrom row1373Orientation.signs (fun _ => false) box1373_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box1373_5_gram8_run box1373_5_gram8_left_eq box1373_5_gram8_right_eq box1373_5_gram9_checked box1373_5_gram12_checked

private def box1373_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram7_right.bind (run row1373Orientation.signs 2 0x80748753))).map Grid.toRows)
private def box1373_5_gram13_run0 : Option (Grid 12) := box1373_5_gram13_run0Rows.map Grid.ofRows
private theorem box1373_5_gram13_run0_eq : (box1373_5_gram7_right.bind (run row1373Orientation.signs 2 0x80748753)) = box1373_5_gram13_run0 := by decide +kernel

private theorem box1373_5_gram13_run : box1373_5_gram7_right.bind (run row1373Orientation.signs 2 0x80748753) = box1373_5_gram13_run0 :=
  box1373_5_gram13_run0_eq

def box1373_5_gram13 : Tree 12 := .close 2 0x80748753
private theorem box1373_5_gram13_checked : box1373_5_gram13.checkToFrom row1373Orientation.signs (fun _ => false) box1373_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box1373_5_gram13_run (by decide +kernel)

def box1373_5_gram7 : Tree 12 := .split 0 0x0 3 5 (-76116485673726) box1373_5_gram8 box1373_5_gram13
private theorem box1373_5_gram7_checked : box1373_5_gram7.checkToFrom row1373Orientation.signs (fun _ => false) box1373_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box1373_5_gram7_run box1373_5_gram7_left_eq box1373_5_gram7_right_eq box1373_5_gram8_checked box1373_5_gram13_checked

def box1373_5_gram5 : Tree 12 := .split 7 0x8753a453a385a375538454835473 0 5 (65738790323292) box1373_5_gram6 box1373_5_gram7
private theorem box1373_5_gram5_checked : box1373_5_gram5.checkToFrom row1373Orientation.signs (fun _ => false) box1373_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box1373_5_gram5_run box1373_5_gram5_left_eq box1373_5_gram5_right_eq box1373_5_gram6_checked box1373_5_gram7_checked

def box1373_5_gram1 : Tree 12 := .split 1 0x2150 3 5 (-117370090155076) box1373_5_gram2 box1373_5_gram5
private theorem box1373_5_gram1_checked : box1373_5_gram1.checkToFrom row1373Orientation.signs (fun _ => false) box1373_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box1373_5_gram1_run box1373_5_gram1_left_eq box1373_5_gram1_right_eq box1373_5_gram2_checked box1373_5_gram5_checked

private def box1373_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram0_right.bind (run row1373Orientation.signs 8 0xa086a0748064a063706340636043405150415470a370643064a780a5a0846084406376434051648050a864a780a5a0846083764364806430a48780a5a0756052405154708750))).map Grid.toRows)
private def box1373_5_gram14_run0 : Option (Grid 12) := box1373_5_gram14_run0Rows.map Grid.ofRows
private theorem box1373_5_gram14_run0_eq : (box1373_5_gram0_right.bind (run row1373Orientation.signs 8 0xa086a0748064a063706340636043405150415470a370643064a780a5a0846084406376434051648050a864a780a5a0846083764364806430a48780a5a0756052405154708750)) = box1373_5_gram14_run0 := by decide +kernel

private def box1373_5_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram14_run0.bind (run row1373Orientation.signs 8 0xa086a0748064a063706340636043405150415470a370643064a780a5a0846084406376434051648050a864a780a5a084608376436480))).map Grid.toRows)
private def box1373_5_gram14_run8 : Option (Grid 12) := box1373_5_gram14_run8Rows.map Grid.ofRows
private theorem box1373_5_gram14_run8_eq : (box1373_5_gram14_run0.bind (run row1373Orientation.signs 8 0xa086a0748064a063706340636043405150415470a370643064a780a5a0846084406376434051648050a864a780a5a084608376436480)) = box1373_5_gram14_run8 := by decide +kernel

private def box1373_5_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram14_run8.bind (run row1373Orientation.signs 8 0xa086a0748064a063706340636043405150415470a370643064a780a5a0846084406376434051))).map Grid.toRows)
private def box1373_5_gram14_run16 : Option (Grid 12) := box1373_5_gram14_run16Rows.map Grid.ofRows
private theorem box1373_5_gram14_run16_eq : (box1373_5_gram14_run8.bind (run row1373Orientation.signs 8 0xa086a0748064a063706340636043405150415470a370643064a780a5a0846084406376434051)) = box1373_5_gram14_run16 := by decide +kernel

private def box1373_5_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram14_run16.bind (run row1373Orientation.signs 8 0xa086a0748064a063706340636043405150415470a370))).map Grid.toRows)
private def box1373_5_gram14_run24 : Option (Grid 12) := box1373_5_gram14_run24Rows.map Grid.ofRows
private theorem box1373_5_gram14_run24_eq : (box1373_5_gram14_run16.bind (run row1373Orientation.signs 8 0xa086a0748064a063706340636043405150415470a370)) = box1373_5_gram14_run24 := by decide +kernel

private def box1373_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_5_gram14_run24.bind (run row1373Orientation.signs 3 0xa086a0748064))).map Grid.toRows)
private def box1373_5_gram14_run32 : Option (Grid 12) := box1373_5_gram14_run32Rows.map Grid.ofRows
private theorem box1373_5_gram14_run32_eq : (box1373_5_gram14_run24.bind (run row1373Orientation.signs 3 0xa086a0748064)) = box1373_5_gram14_run32 := by decide +kernel

private theorem box1373_5_gram14_run : box1373_5_gram0_right.bind (run row1373Orientation.signs 35 0xa086a0748064a063706340636043405150415470a370643064a780a5a0846084406376434051648050a864a780a5a0846083764364806430a48780a5a0756052405154708750) = box1373_5_gram14_run32 :=
  run_from_eq row1373Orientation.signs 8 27 0xa086a0748064a063706340636043405150415470a370643064a780a5a0846084406376434051648050a864a780a5a0846083764364806430a48780a5a0756052405154708750 box1373_5_gram14_run0_eq (run_from_eq row1373Orientation.signs 8 19 0xa086a0748064a063706340636043405150415470a370643064a780a5a0846084406376434051648050a864a780a5a084608376436480 box1373_5_gram14_run8_eq (run_from_eq row1373Orientation.signs 8 11 0xa086a0748064a063706340636043405150415470a370643064a780a5a0846084406376434051 box1373_5_gram14_run16_eq (run_from_eq row1373Orientation.signs 8 3 0xa086a0748064a063706340636043405150415470a370 box1373_5_gram14_run24_eq (box1373_5_gram14_run32_eq))))

def box1373_5_gram14 : Tree 12 := .close 35 0xa086a0748064a063706340636043405150415470a370643064a780a5a0846084406376434051648050a864a780a5a0846083764364806430a48780a5a0756052405154708750
private theorem box1373_5_gram14_checked : box1373_5_gram14.checkToFrom row1373Orientation.signs (fun _ => false) box1373_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box1373_5_gram14_run (by decide +kernel)

def box1373_5_gram0 : Tree 12 := .split 20 0x4031a865a265826531849143843165a8a195a86591843184843195a865a8a8653184658284313180 0 5 (112494026408898) box1373_5_gram1 box1373_5_gram14
private theorem box1373_5_gram0_checked : box1373_5_gram0.checkToFrom row1373Orientation.signs (fun _ => false) box1373_5_start = true :=
  Tree.checkToFrom_split_eq box1373_5_gram0_run box1373_5_gram0_left_eq box1373_5_gram0_right_eq box1373_5_gram1_checked box1373_5_gram14_checked

def box1373_5 : CoherenceTree 12 := .box box1373_5_gram0

theorem box1373_5_checked : box1373_5.withAngles row1373Pattern row1373Orientation.signs row1373Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row1373Pattern) (s := row1373Orientation.signs) (cuts := row1373Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box1373_5_gram0)
    box1373_5_start_eq box1373_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
