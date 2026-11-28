module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box04.Bounds

/-! # Gram checks for row 29424 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29424_4_gram17_run : box29424_4_gram7_right.bind (run row29424Orientation.signs 0 0x0) = box29424_4_gram7_right :=
  run_from_zero row29424Orientation.signs 0 box29424_4_gram7_right

private def box29424_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_4_gram7_right 0 0 2 4 (-140343515282127) false).map Grid.toRows)
private def box29424_4_gram17_left : Option (Grid 12) := box29424_4_gram17_leftRows.map Grid.ofRows
private theorem box29424_4_gram17_left_eq : splitChild? row29424Orientation.signs box29424_4_gram7_right 0 0 2 4 (-140343515282127) false = box29424_4_gram17_left := by decide +kernel

private def box29424_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_4_gram7_right 0 0 2 4 (-140343515282127) true).map Grid.toRows)
private def box29424_4_gram17_right : Option (Grid 12) := box29424_4_gram17_rightRows.map Grid.ofRows
private theorem box29424_4_gram17_right_eq : splitChild? row29424Orientation.signs box29424_4_gram7_right 0 0 2 4 (-140343515282127) true = box29424_4_gram17_right := by decide +kernel

private def box29424_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram17_left.bind (run row29424Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29424_4_gram18_run0 : Option (Grid 12) := box29424_4_gram18_run0Rows.map Grid.ofRows
private theorem box29424_4_gram18_run0_eq : (box29424_4_gram17_left.bind (run row29424Orientation.signs 1 0x4120)) = box29424_4_gram18_run0 := by decide +kernel

private theorem box29424_4_gram18_run : box29424_4_gram17_left.bind (run row29424Orientation.signs 1 0x4120) = box29424_4_gram18_run0 :=
  box29424_4_gram18_run0_eq

def box29424_4_gram18 : Tree 12 := .close 1 0x4120
private theorem box29424_4_gram18_checked : box29424_4_gram18.checkToFrom row29424Orientation.signs (fun _ => false) box29424_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box29424_4_gram18_run (by decide +kernel)

private def box29424_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram17_right.bind (run row29424Orientation.signs 4 0x6021617421747642))).map Grid.toRows)
private def box29424_4_gram19_run0 : Option (Grid 12) := box29424_4_gram19_run0Rows.map Grid.ofRows
private theorem box29424_4_gram19_run0_eq : (box29424_4_gram17_right.bind (run row29424Orientation.signs 4 0x6021617421747642)) = box29424_4_gram19_run0 := by decide +kernel

private theorem box29424_4_gram19_run : box29424_4_gram17_right.bind (run row29424Orientation.signs 4 0x6021617421747642) = box29424_4_gram19_run0 :=
  box29424_4_gram19_run0_eq

private def box29424_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_4_gram19_run0 0 0 0 8 (183180464650324) false).map Grid.toRows)
private def box29424_4_gram19_left : Option (Grid 12) := box29424_4_gram19_leftRows.map Grid.ofRows
private theorem box29424_4_gram19_left_eq : splitChild? row29424Orientation.signs box29424_4_gram19_run0 0 0 0 8 (183180464650324) false = box29424_4_gram19_left := by decide +kernel

private def box29424_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_4_gram19_run0 0 0 0 8 (183180464650324) true).map Grid.toRows)
private def box29424_4_gram19_right : Option (Grid 12) := box29424_4_gram19_rightRows.map Grid.ofRows
private theorem box29424_4_gram19_right_eq : splitChild? row29424Orientation.signs box29424_4_gram19_run0 0 0 0 8 (183180464650324) true = box29424_4_gram19_right := by decide +kernel

private def box29424_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram19_left.bind (run row29424Orientation.signs 14 0x70828341874070828472874081407082847287408472876084208120))).map Grid.toRows)
private def box29424_4_gram20_run0 : Option (Grid 12) := box29424_4_gram20_run0Rows.map Grid.ofRows
private theorem box29424_4_gram20_run0_eq : (box29424_4_gram19_left.bind (run row29424Orientation.signs 14 0x70828341874070828472874081407082847287408472876084208120)) = box29424_4_gram20_run0 := by decide +kernel

private theorem box29424_4_gram20_run : box29424_4_gram19_left.bind (run row29424Orientation.signs 14 0x70828341874070828472874081407082847287408472876084208120) = box29424_4_gram20_run0 :=
  box29424_4_gram20_run0_eq

private def box29424_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_4_gram20_run0 0 0 2 4 (-121076355051708) false).map Grid.toRows)
private def box29424_4_gram20_left : Option (Grid 12) := box29424_4_gram20_leftRows.map Grid.ofRows
private theorem box29424_4_gram20_left_eq : splitChild? row29424Orientation.signs box29424_4_gram20_run0 0 0 2 4 (-121076355051708) false = box29424_4_gram20_left := by decide +kernel

private def box29424_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_4_gram20_run0 0 0 2 4 (-121076355051708) true).map Grid.toRows)
private def box29424_4_gram20_right : Option (Grid 12) := box29424_4_gram20_rightRows.map Grid.ofRows
private theorem box29424_4_gram20_right_eq : splitChild? row29424Orientation.signs box29424_4_gram20_run0 0 0 2 4 (-121076355051708) true = box29424_4_gram20_right := by decide +kernel

private def box29424_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram20_left.bind (run row29424Orientation.signs 32 0x6321b165a674617421748392b192913265b19281b26163407140b165b763b392b192b7627062913265b19281b2617341b396b165617421746074b192913265b19281b261962163213270734063407140b1656584b19270629132928154718561b261617421746074706291329281754173413270734081407140b1656584217460747082847271627062764260428740324071408420))).map Grid.toRows)
private def box29424_4_gram21_run0 : Option (Grid 12) := box29424_4_gram21_run0Rows.map Grid.ofRows
private theorem box29424_4_gram21_run0_eq : (box29424_4_gram20_left.bind (run row29424Orientation.signs 32 0x6321b165a674617421748392b192913265b19281b26163407140b165b763b392b192b7627062913265b19281b2617341b396b165617421746074b192913265b19281b261962163213270734063407140b1656584b19270629132928154718561b261617421746074706291329281754173413270734081407140b1656584217460747082847271627062764260428740324071408420)) = box29424_4_gram21_run0 := by decide +kernel

private def box29424_4_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram21_run0.bind (run row29424Orientation.signs 32 0x6321b165a674617421748392b192913265b19281b26163407140b165b763b392b192b7627062913265b19281b2617341b396b165617421746074b192913265b19281b261962163213270734063407140b1656584b192))).map Grid.toRows)
private def box29424_4_gram21_run32 : Option (Grid 12) := box29424_4_gram21_run32Rows.map Grid.ofRows
private theorem box29424_4_gram21_run32_eq : (box29424_4_gram21_run0.bind (run row29424Orientation.signs 32 0x6321b165a674617421748392b192913265b19281b26163407140b165b763b392b192b7627062913265b19281b2617341b396b165617421746074b192913265b19281b261962163213270734063407140b1656584b192)) = box29424_4_gram21_run32 := by decide +kernel

private def box29424_4_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram21_run32.bind (run row29424Orientation.signs 11 0x6321b165a674617421748392b192913265b19281b261))).map Grid.toRows)
private def box29424_4_gram21_run64 : Option (Grid 12) := box29424_4_gram21_run64Rows.map Grid.ofRows
private theorem box29424_4_gram21_run64_eq : (box29424_4_gram21_run32.bind (run row29424Orientation.signs 11 0x6321b165a674617421748392b192913265b19281b261)) = box29424_4_gram21_run64 := by decide +kernel

private theorem box29424_4_gram21_run : box29424_4_gram20_left.bind (run row29424Orientation.signs 75 0x6321b165a674617421748392b192913265b19281b26163407140b165b763b392b192b7627062913265b19281b2617341b396b165617421746074b192913265b19281b261962163213270734063407140b1656584b19270629132928154718561b261617421746074706291329281754173413270734081407140b1656584217460747082847271627062764260428740324071408420) = box29424_4_gram21_run64 :=
  run_from_eq row29424Orientation.signs 32 43 0x6321b165a674617421748392b192913265b19281b26163407140b165b763b392b192b7627062913265b19281b2617341b396b165617421746074b192913265b19281b261962163213270734063407140b1656584b19270629132928154718561b261617421746074706291329281754173413270734081407140b1656584217460747082847271627062764260428740324071408420 box29424_4_gram21_run0_eq (run_from_eq row29424Orientation.signs 32 11 0x6321b165a674617421748392b192913265b19281b26163407140b165b763b392b192b7627062913265b19281b2617341b396b165617421746074b192913265b19281b261962163213270734063407140b1656584b192 box29424_4_gram21_run32_eq (box29424_4_gram21_run64_eq))

private def box29424_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_4_gram21_run64 0 0 0 8 (171953165638897) false).map Grid.toRows)
private def box29424_4_gram21_left : Option (Grid 12) := box29424_4_gram21_leftRows.map Grid.ofRows
private theorem box29424_4_gram21_left_eq : splitChild? row29424Orientation.signs box29424_4_gram21_run64 0 0 0 8 (171953165638897) false = box29424_4_gram21_left := by decide +kernel

private def box29424_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_4_gram21_run64 0 0 0 8 (171953165638897) true).map Grid.toRows)
private def box29424_4_gram21_right : Option (Grid 12) := box29424_4_gram21_rightRows.map Grid.ofRows
private theorem box29424_4_gram21_right_eq : splitChild? row29424Orientation.signs box29424_4_gram21_run64 0 0 0 8 (171953165638897) true = box29424_4_gram21_right := by decide +kernel

private def box29424_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram21_left.bind (run row29424Orientation.signs 32 0xb18585a4b1929132b891b2919281b8618561b2618621a470a09885a7b1656174217475b365b3b7639043b392a072913265b1b2919281a4715471b261b751942163407140a287a186a6846084b192708286729132928132808740834081408420))).map Grid.toRows)
private def box29424_4_gram22_run0 : Option (Grid 12) := box29424_4_gram22_run0Rows.map Grid.ofRows
private theorem box29424_4_gram22_run0_eq : (box29424_4_gram21_left.bind (run row29424Orientation.signs 32 0xb18585a4b1929132b891b2919281b8618561b2618621a470a09885a7b1656174217475b365b3b7639043b392a072913265b1b2919281a4715471b261b751942163407140a287a186a6846084b192708286729132928132808740834081408420)) = box29424_4_gram22_run0 := by decide +kernel

private def box29424_4_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram22_run0.bind (run row29424Orientation.signs 16 0xb18585a4b1929132b891b2919281b8618561b2618621a470a09885a7b1656174))).map Grid.toRows)
private def box29424_4_gram22_run32 : Option (Grid 12) := box29424_4_gram22_run32Rows.map Grid.ofRows
private theorem box29424_4_gram22_run32_eq : (box29424_4_gram22_run0.bind (run row29424Orientation.signs 16 0xb18585a4b1929132b891b2919281b8618561b2618621a470a09885a7b1656174)) = box29424_4_gram22_run32 := by decide +kernel

private theorem box29424_4_gram22_run : box29424_4_gram21_left.bind (run row29424Orientation.signs 48 0xb18585a4b1929132b891b2919281b8618561b2618621a470a09885a7b1656174217475b365b3b7639043b392a072913265b1b2919281a4715471b261b751942163407140a287a186a6846084b192708286729132928132808740834081408420) = box29424_4_gram22_run32 :=
  run_from_eq row29424Orientation.signs 32 16 0xb18585a4b1929132b891b2919281b8618561b2618621a470a09885a7b1656174217475b365b3b7639043b392a072913265b1b2919281a4715471b261b751942163407140a287a186a6846084b192708286729132928132808740834081408420 box29424_4_gram22_run0_eq (box29424_4_gram22_run32_eq)

def box29424_4_gram22 : Tree 12 := .close 48 0xb18585a4b1929132b891b2919281b8618561b2618621a470a09885a7b1656174217475b365b3b7639043b392a072913265b1b2919281a4715471b261b751942163407140a287a186a6846084b192708286729132928132808740834081408420
private theorem box29424_4_gram22_checked : box29424_4_gram22.checkToFrom row29424Orientation.signs (fun _ => false) box29424_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box29424_4_gram22_run (by decide +kernel)

private def box29424_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram21_right.bind (run row29424Orientation.signs 32 0xb764b753b392b472b29192817561b261b75176515321813065b875a885a7b48687a5b16565b352b35273b3928392b1929132b891b2919281b86185617561b2618621813085a7b16575b365b3b3928392b192913265b1b2919281b761b2615261b7518130b1658392b192913265b1b2919281b261328087408340814081308420))).map Grid.toRows)
private def box29424_4_gram23_run0 : Option (Grid 12) := box29424_4_gram23_run0Rows.map Grid.ofRows
private theorem box29424_4_gram23_run0_eq : (box29424_4_gram21_right.bind (run row29424Orientation.signs 32 0xb764b753b392b472b29192817561b261b75176515321813065b875a885a7b48687a5b16565b352b35273b3928392b1929132b891b2919281b86185617561b2618621813085a7b16575b365b3b3928392b192913265b1b2919281b761b2615261b7518130b1658392b192913265b1b2919281b261328087408340814081308420)) = box29424_4_gram23_run0 := by decide +kernel

private def box29424_4_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram23_run0.bind (run row29424Orientation.signs 32 0xb764b753b392b472b29192817561b261b75176515321813065b875a885a7b48687a5b16565b352b35273b3928392b1929132b891b2919281b86185617561b261))).map Grid.toRows)
private def box29424_4_gram23_run32 : Option (Grid 12) := box29424_4_gram23_run32Rows.map Grid.ofRows
private theorem box29424_4_gram23_run32_eq : (box29424_4_gram23_run0.bind (run row29424Orientation.signs 32 0xb764b753b392b472b29192817561b261b75176515321813065b875a885a7b48687a5b16565b352b35273b3928392b1929132b891b2919281b86185617561b261)) = box29424_4_gram23_run32 := by decide +kernel

private theorem box29424_4_gram23_run : box29424_4_gram21_right.bind (run row29424Orientation.signs 64 0xb764b753b392b472b29192817561b261b75176515321813065b875a885a7b48687a5b16565b352b35273b3928392b1929132b891b2919281b86185617561b2618621813085a7b16575b365b3b3928392b192913265b1b2919281b761b2615261b7518130b1658392b192913265b1b2919281b261328087408340814081308420) = box29424_4_gram23_run32 :=
  run_from_eq row29424Orientation.signs 32 32 0xb764b753b392b472b29192817561b261b75176515321813065b875a885a7b48687a5b16565b352b35273b3928392b1929132b891b2919281b86185617561b2618621813085a7b16575b365b3b3928392b192913265b1b2919281b761b2615261b7518130b1658392b192913265b1b2919281b261328087408340814081308420 box29424_4_gram23_run0_eq (box29424_4_gram23_run32_eq)

def box29424_4_gram23 : Tree 12 := .close 64 0xb764b753b392b472b29192817561b261b75176515321813065b875a885a7b48687a5b16565b352b35273b3928392b1929132b891b2919281b86185617561b2618621813085a7b16575b365b3b3928392b192913265b1b2919281b761b2615261b7518130b1658392b192913265b1b2919281b261328087408340814081308420
private theorem box29424_4_gram23_checked : box29424_4_gram23.checkToFrom row29424Orientation.signs (fun _ => false) box29424_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box29424_4_gram23_run (by decide +kernel)

def box29424_4_gram21 : Tree 12 := .split 75 0x6321b165a674617421748392b192913265b19281b26163407140b165b763b392b192b7627062913265b19281b2617341b396b165617421746074b192913265b19281b261962163213270734063407140b1656584b19270629132928154718561b261617421746074706291329281754173413270734081407140b1656584217460747082847271627062764260428740324071408420 0 8 (171953165638897) box29424_4_gram22 box29424_4_gram23
private theorem box29424_4_gram21_checked : box29424_4_gram21.checkToFrom row29424Orientation.signs (fun _ => false) box29424_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box29424_4_gram21_run box29424_4_gram21_left_eq box29424_4_gram21_right_eq box29424_4_gram22_checked box29424_4_gram23_checked

private def box29424_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram20_right.bind (run row29424Orientation.signs 32 0xa19881a6a165a68465b38493b392913265b19281b261862194216321a970a470813021308320a098a186a086a6846174b192a0829082a6729732913290329281b2618621b32173403240714081303210b1656584a28461747062764260429132928132419731602173408140714021408420))).map Grid.toRows)
private def box29424_4_gram24_run0 : Option (Grid 12) := box29424_4_gram24_run0Rows.map Grid.ofRows
private theorem box29424_4_gram24_run0_eq : (box29424_4_gram20_right.bind (run row29424Orientation.signs 32 0xa19881a6a165a68465b38493b392913265b19281b261862194216321a970a470813021308320a098a186a086a6846174b192a0829082a6729732913290329281b2618621b32173403240714081303210b1656584a28461747062764260429132928132419731602173408140714021408420)) = box29424_4_gram24_run0 := by decide +kernel

private def box29424_4_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram24_run0.bind (run row29424Orientation.signs 25 0xa19881a6a165a68465b38493b392913265b19281b261862194216321a970a470813021308320a098a186a086a6846174b192))).map Grid.toRows)
private def box29424_4_gram24_run32 : Option (Grid 12) := box29424_4_gram24_run32Rows.map Grid.ofRows
private theorem box29424_4_gram24_run32_eq : (box29424_4_gram24_run0.bind (run row29424Orientation.signs 25 0xa19881a6a165a68465b38493b392913265b19281b261862194216321a970a470813021308320a098a186a086a6846174b192)) = box29424_4_gram24_run32 := by decide +kernel

private theorem box29424_4_gram24_run : box29424_4_gram20_right.bind (run row29424Orientation.signs 57 0xa19881a6a165a68465b38493b392913265b19281b261862194216321a970a470813021308320a098a186a086a6846174b192a0829082a6729732913290329281b2618621b32173403240714081303210b1656584a28461747062764260429132928132419731602173408140714021408420) = box29424_4_gram24_run32 :=
  run_from_eq row29424Orientation.signs 32 25 0xa19881a6a165a68465b38493b392913265b19281b261862194216321a970a470813021308320a098a186a086a6846174b192a0829082a6729732913290329281b2618621b32173403240714081303210b1656584a28461747062764260429132928132419731602173408140714021408420 box29424_4_gram24_run0_eq (box29424_4_gram24_run32_eq)

def box29424_4_gram24 : Tree 12 := .close 57 0xa19881a6a165a68465b38493b392913265b19281b261862194216321a970a470813021308320a098a186a086a6846174b192a0829082a6729732913290329281b2618621b32173403240714081303210b1656584a28461747062764260429132928132419731602173408140714021408420
private theorem box29424_4_gram24_checked : box29424_4_gram24.checkToFrom row29424Orientation.signs (fun _ => false) box29424_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box29424_4_gram24_run (by decide +kernel)

def box29424_4_gram20 : Tree 12 := .split 14 0x70828341874070828472874081407082847287408472876084208120 2 4 (-121076355051708) box29424_4_gram21 box29424_4_gram24
private theorem box29424_4_gram20_checked : box29424_4_gram20.checkToFrom row29424Orientation.signs (fun _ => false) box29424_4_gram19_left = true :=
  Tree.checkToFrom_split_eq box29424_4_gram20_run box29424_4_gram20_left_eq box29424_4_gram20_right_eq box29424_4_gram21_checked box29424_4_gram24_checked

private def box29424_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram19_right.bind (run row29424Orientation.signs 3 0x968181308320))).map Grid.toRows)
private def box29424_4_gram25_run0 : Option (Grid 12) := box29424_4_gram25_run0Rows.map Grid.ofRows
private theorem box29424_4_gram25_run0_eq : (box29424_4_gram19_right.bind (run row29424Orientation.signs 3 0x968181308320)) = box29424_4_gram25_run0 := by decide +kernel

private theorem box29424_4_gram25_run : box29424_4_gram19_right.bind (run row29424Orientation.signs 3 0x968181308320) = box29424_4_gram25_run0 :=
  box29424_4_gram25_run0_eq

private def box29424_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_4_gram25_run0 0 0 2 4 (-121076355051708) false).map Grid.toRows)
private def box29424_4_gram25_left : Option (Grid 12) := box29424_4_gram25_leftRows.map Grid.ofRows
private theorem box29424_4_gram25_left_eq : splitChild? row29424Orientation.signs box29424_4_gram25_run0 0 0 2 4 (-121076355051708) false = box29424_4_gram25_left := by decide +kernel

private def box29424_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_4_gram25_run0 0 0 2 4 (-121076355051708) true).map Grid.toRows)
private def box29424_4_gram25_right : Option (Grid 12) := box29424_4_gram25_rightRows.map Grid.ofRows
private theorem box29424_4_gram25_right_eq : splitChild? row29424Orientation.signs box29424_4_gram25_run0 0 0 2 4 (-121076355051708) true = box29424_4_gram25_right := by decide +kernel

private def box29424_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram25_left.bind (run row29424Orientation.signs 19 0x8472876183218140813084728372976187619731734061742174716270627642604232408420))).map Grid.toRows)
private def box29424_4_gram26_run0 : Option (Grid 12) := box29424_4_gram26_run0Rows.map Grid.ofRows
private theorem box29424_4_gram26_run0_eq : (box29424_4_gram25_left.bind (run row29424Orientation.signs 19 0x8472876183218140813084728372976187619731734061742174716270627642604232408420)) = box29424_4_gram26_run0 := by decide +kernel

private theorem box29424_4_gram26_run : box29424_4_gram25_left.bind (run row29424Orientation.signs 19 0x8472876183218140813084728372976187619731734061742174716270627642604232408420) = box29424_4_gram26_run0 :=
  box29424_4_gram26_run0_eq

private def box29424_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_4_gram26_run0 0 0 0 8 (194407763661750) false).map Grid.toRows)
private def box29424_4_gram26_left : Option (Grid 12) := box29424_4_gram26_leftRows.map Grid.ofRows
private theorem box29424_4_gram26_left_eq : splitChild? row29424Orientation.signs box29424_4_gram26_run0 0 0 0 8 (194407763661750) false = box29424_4_gram26_left := by decide +kernel

private def box29424_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_4_gram26_run0 0 0 0 8 (194407763661750) true).map Grid.toRows)
private def box29424_4_gram26_right : Option (Grid 12) := box29424_4_gram26_rightRows.map Grid.ofRows
private theorem box29424_4_gram26_right_eq : splitChild? row29424Orientation.signs box29424_4_gram26_run0 0 0 0 8 (194407763661750) true = box29424_4_gram26_right := by decide +kernel

private def box29424_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram26_left.bind (run row29424Orientation.signs 32 0xb165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291a471b26184308130b396a186b165a684a6748392b192913265b1b29196819281b261862184308130b1658392b192913265b1b2919281b26191329281526163218130b196b1656174217483929681658171407082867291329281876186213280834081408130))).map Grid.toRows)
private def box29424_4_gram27_run0 : Option (Grid 12) := box29424_4_gram27_run0Rows.map Grid.ofRows
private theorem box29424_4_gram27_run0_eq : (box29424_4_gram26_left.bind (run row29424Orientation.signs 32 0xb165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291a471b26184308130b396a186b165a684a6748392b192913265b1b29196819281b261862184308130b1658392b192913265b1b2919281b26191329281526163218130b196b1656174217483929681658171407082867291329281876186213280834081408130)) = box29424_4_gram27_run0 := by decide +kernel

private def box29424_4_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram27_run0.bind (run row29424Orientation.signs 32 0xb165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291a471b26184308130b396a186b165a684a6748392b192913265b1b29196819281b26186218430))).map Grid.toRows)
private def box29424_4_gram27_run32 : Option (Grid 12) := box29424_4_gram27_run32Rows.map Grid.ofRows
private theorem box29424_4_gram27_run32_eq : (box29424_4_gram27_run0.bind (run row29424Orientation.signs 32 0xb165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291a471b26184308130b396a186b165a684a6748392b192913265b1b29196819281b26186218430)) = box29424_4_gram27_run32 := by decide +kernel

private def box29424_4_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram27_run32.bind (run row29424Orientation.signs 1 0xb165))).map Grid.toRows)
private def box29424_4_gram27_run64 : Option (Grid 12) := box29424_4_gram27_run64Rows.map Grid.ofRows
private theorem box29424_4_gram27_run64_eq : (box29424_4_gram27_run32.bind (run row29424Orientation.signs 1 0xb165)) = box29424_4_gram27_run64 := by decide +kernel

private theorem box29424_4_gram27_run : box29424_4_gram26_left.bind (run row29424Orientation.signs 65 0xb165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291a471b26184308130b396a186b165a684a6748392b192913265b1b29196819281b261862184308130b1658392b192913265b1b2919281b26191329281526163218130b196b1656174217483929681658171407082867291329281876186213280834081408130) = box29424_4_gram27_run64 :=
  run_from_eq row29424Orientation.signs 32 33 0xb165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291a471b26184308130b396a186b165a684a6748392b192913265b1b29196819281b261862184308130b1658392b192913265b1b2919281b26191329281526163218130b196b1656174217483929681658171407082867291329281876186213280834081408130 box29424_4_gram27_run0_eq (run_from_eq row29424Orientation.signs 32 1 0xb165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291a471b26184308130b396a186b165a684a6748392b192913265b1b29196819281b26186218430 box29424_4_gram27_run32_eq (box29424_4_gram27_run64_eq))

private def box29424_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_4_gram27_run64 0 0 2 4 (-130709935166918) false).map Grid.toRows)
private def box29424_4_gram27_left : Option (Grid 12) := box29424_4_gram27_leftRows.map Grid.ofRows
private theorem box29424_4_gram27_left_eq : splitChild? row29424Orientation.signs box29424_4_gram27_run64 0 0 2 4 (-130709935166918) false = box29424_4_gram27_left := by decide +kernel

private def box29424_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_4_gram27_run64 0 0 2 4 (-130709935166918) true).map Grid.toRows)
private def box29424_4_gram27_right : Option (Grid 12) := box29424_4_gram27_rightRows.map Grid.ofRows
private theorem box29424_4_gram27_right_eq : splitChild? row29424Orientation.signs box29424_4_gram27_run64 0 0 2 4 (-130709935166918) true = box29424_4_gram27_right := by decide +kernel

private def box29424_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram27_left.bind (run row29424Orientation.signs 32 0xa672a261a65165b8a19885a7a687a18675b3b392a982a672b762b891b2919281b861b26175417340814071408130a287617421748392b1928672847271627062874276426042913232408420))).map Grid.toRows)
private def box29424_4_gram28_run0 : Option (Grid 12) := box29424_4_gram28_run0Rows.map Grid.ofRows
private theorem box29424_4_gram28_run0_eq : (box29424_4_gram27_left.bind (run row29424Orientation.signs 32 0xa672a261a65165b8a19885a7a687a18675b3b392a982a672b762b891b2919281b861b26175417340814071408130a287617421748392b1928672847271627062874276426042913232408420)) = box29424_4_gram28_run0 := by decide +kernel

private def box29424_4_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram28_run0.bind (run row29424Orientation.signs 6 0xa672a261a65165b8a19885a7))).map Grid.toRows)
private def box29424_4_gram28_run32 : Option (Grid 12) := box29424_4_gram28_run32Rows.map Grid.ofRows
private theorem box29424_4_gram28_run32_eq : (box29424_4_gram28_run0.bind (run row29424Orientation.signs 6 0xa672a261a65165b8a19885a7)) = box29424_4_gram28_run32 := by decide +kernel

private theorem box29424_4_gram28_run : box29424_4_gram27_left.bind (run row29424Orientation.signs 38 0xa672a261a65165b8a19885a7a687a18675b3b392a982a672b762b891b2919281b861b26175417340814071408130a287617421748392b1928672847271627062874276426042913232408420) = box29424_4_gram28_run32 :=
  run_from_eq row29424Orientation.signs 32 6 0xa672a261a65165b8a19885a7a687a18675b3b392a982a672b762b891b2919281b861b26175417340814071408130a287617421748392b1928672847271627062874276426042913232408420 box29424_4_gram28_run0_eq (box29424_4_gram28_run32_eq)

def box29424_4_gram28 : Tree 12 := .close 38 0xa672a261a65165b8a19885a7a687a18675b3b392a982a672b762b891b2919281b861b26175417340814071408130a287617421748392b1928672847271627062874276426042913232408420
private theorem box29424_4_gram28_checked : box29424_4_gram28.checkToFrom row29424Orientation.signs (fun _ => false) box29424_4_gram27_left = true :=
  Tree.checkToFrom_close_eq box29424_4_gram28_run (by decide +kernel)

private def box29424_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram27_right.bind (run row29424Orientation.signs 32 0xb8a4ba848493ba53b492b3928392a382a472b2919281b861b261ba51a25186219421532132408140943084308130a287a186b165a684a6746174876452b39043b3928392b1929082716287427642913265b1b29192815281b261324186219421814021408420))).map Grid.toRows)
private def box29424_4_gram29_run0 : Option (Grid 12) := box29424_4_gram29_run0Rows.map Grid.ofRows
private theorem box29424_4_gram29_run0_eq : (box29424_4_gram27_right.bind (run row29424Orientation.signs 32 0xb8a4ba848493ba53b492b3928392a382a472b2919281b861b261ba51a25186219421532132408140943084308130a287a186b165a684a6746174876452b39043b3928392b1929082716287427642913265b1b29192815281b261324186219421814021408420)) = box29424_4_gram29_run0 := by decide +kernel

private def box29424_4_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram29_run0.bind (run row29424Orientation.signs 19 0xb8a4ba848493ba53b492b3928392a382a472b2919281b861b261ba51a2518621942153213240))).map Grid.toRows)
private def box29424_4_gram29_run32 : Option (Grid 12) := box29424_4_gram29_run32Rows.map Grid.ofRows
private theorem box29424_4_gram29_run32_eq : (box29424_4_gram29_run0.bind (run row29424Orientation.signs 19 0xb8a4ba848493ba53b492b3928392a382a472b2919281b861b261ba51a2518621942153213240)) = box29424_4_gram29_run32 := by decide +kernel

private theorem box29424_4_gram29_run : box29424_4_gram27_right.bind (run row29424Orientation.signs 51 0xb8a4ba848493ba53b492b3928392a382a472b2919281b861b261ba51a25186219421532132408140943084308130a287a186b165a684a6746174876452b39043b3928392b1929082716287427642913265b1b29192815281b261324186219421814021408420) = box29424_4_gram29_run32 :=
  run_from_eq row29424Orientation.signs 32 19 0xb8a4ba848493ba53b492b3928392a382a472b2919281b861b261ba51a25186219421532132408140943084308130a287a186b165a684a6746174876452b39043b3928392b1929082716287427642913265b1b29192815281b261324186219421814021408420 box29424_4_gram29_run0_eq (box29424_4_gram29_run32_eq)

def box29424_4_gram29 : Tree 12 := .close 51 0xb8a4ba848493ba53b492b3928392a382a472b2919281b861b261ba51a25186219421532132408140943084308130a287a186b165a684a6746174876452b39043b3928392b1929082716287427642913265b1b29192815281b261324186219421814021408420
private theorem box29424_4_gram29_checked : box29424_4_gram29.checkToFrom row29424Orientation.signs (fun _ => false) box29424_4_gram27_right = true :=
  Tree.checkToFrom_close_eq box29424_4_gram29_run (by decide +kernel)

def box29424_4_gram27 : Tree 12 := .split 65 0xb165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291a471b26184308130b396a186b165a684a6748392b192913265b1b29196819281b261862184308130b1658392b192913265b1b2919281b26191329281526163218130b196b1656174217483929681658171407082867291329281876186213280834081408130 2 4 (-130709935166918) box29424_4_gram28 box29424_4_gram29
private theorem box29424_4_gram27_checked : box29424_4_gram27.checkToFrom row29424Orientation.signs (fun _ => false) box29424_4_gram26_left = true :=
  Tree.checkToFrom_split_eq box29424_4_gram27_run box29424_4_gram27_left_eq box29424_4_gram27_right_eq box29424_4_gram28_checked box29424_4_gram29_checked

private def box29424_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram26_right.bind (run row29424Orientation.signs 8 0x90829281913292818340814084308130))).map Grid.toRows)
private def box29424_4_gram30_run0 : Option (Grid 12) := box29424_4_gram30_run0Rows.map Grid.ofRows
private theorem box29424_4_gram30_run0_eq : (box29424_4_gram26_right.bind (run row29424Orientation.signs 8 0x90829281913292818340814084308130)) = box29424_4_gram30_run0 := by decide +kernel

private theorem box29424_4_gram30_run : box29424_4_gram26_right.bind (run row29424Orientation.signs 8 0x90829281913292818340814084308130) = box29424_4_gram30_run0 :=
  box29424_4_gram30_run0_eq

private def box29424_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_4_gram30_run0 0 0 2 4 (-130709935166918) false).map Grid.toRows)
private def box29424_4_gram30_left : Option (Grid 12) := box29424_4_gram30_leftRows.map Grid.ofRows
private theorem box29424_4_gram30_left_eq : splitChild? row29424Orientation.signs box29424_4_gram30_run0 0 0 2 4 (-130709935166918) false = box29424_4_gram30_left := by decide +kernel

private def box29424_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_4_gram30_run0 0 0 2 4 (-130709935166918) true).map Grid.toRows)
private def box29424_4_gram30_right : Option (Grid 12) := box29424_4_gram30_rightRows.map Grid.ofRows
private theorem box29424_4_gram30_right_eq : splitChild? row29424Orientation.signs box29424_4_gram30_run0 0 0 2 4 (-130709935166918) true = box29424_4_gram30_right := by decide +kernel

private def box29424_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram30_left.bind (run row29424Orientation.signs 32 0xba73b753b392b762753252b1b2919281b2615261ba51a370814084308130a398a198a098a386b186a186b1658392908286728742913265b1b8919281a971a961b861843081303298a687b396a186a684617421748392b1929782a6728672874297329132b29196819281b2618340734063408140714084308130a287b1656584a28461742174607483928472716270628742764260429132632132408420))).map Grid.toRows)
private def box29424_4_gram31_run0 : Option (Grid 12) := box29424_4_gram31_run0Rows.map Grid.ofRows
private theorem box29424_4_gram31_run0_eq : (box29424_4_gram30_left.bind (run row29424Orientation.signs 32 0xba73b753b392b762753252b1b2919281b2615261ba51a370814084308130a398a198a098a386b186a186b1658392908286728742913265b1b8919281a971a961b861843081303298a687b396a186a684617421748392b1929782a6728672874297329132b29196819281b2618340734063408140714084308130a287b1656584a28461742174607483928472716270628742764260429132632132408420)) = box29424_4_gram31_run0 := by decide +kernel

private def box29424_4_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram31_run0.bind (run row29424Orientation.signs 32 0xba73b753b392b762753252b1b2919281b2615261ba51a370814084308130a398a198a098a386b186a186b1658392908286728742913265b1b8919281a971a961b861843081303298a687b396a186a684617421748392b1929782a6728672))).map Grid.toRows)
private def box29424_4_gram31_run32 : Option (Grid 12) := box29424_4_gram31_run32Rows.map Grid.ofRows
private theorem box29424_4_gram31_run32_eq : (box29424_4_gram31_run0.bind (run row29424Orientation.signs 32 0xba73b753b392b762753252b1b2919281b2615261ba51a370814084308130a398a198a098a386b186a186b1658392908286728742913265b1b8919281a971a961b861843081303298a687b396a186a684617421748392b1929782a6728672)) = box29424_4_gram31_run32 := by decide +kernel

private def box29424_4_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram31_run32.bind (run row29424Orientation.signs 15 0xba73b753b392b762753252b1b2919281b2615261ba51a370814084308130))).map Grid.toRows)
private def box29424_4_gram31_run64 : Option (Grid 12) := box29424_4_gram31_run64Rows.map Grid.ofRows
private theorem box29424_4_gram31_run64_eq : (box29424_4_gram31_run32.bind (run row29424Orientation.signs 15 0xba73b753b392b762753252b1b2919281b2615261ba51a370814084308130)) = box29424_4_gram31_run64 := by decide +kernel

private theorem box29424_4_gram31_run : box29424_4_gram30_left.bind (run row29424Orientation.signs 79 0xba73b753b392b762753252b1b2919281b2615261ba51a370814084308130a398a198a098a386b186a186b1658392908286728742913265b1b8919281a971a961b861843081303298a687b396a186a684617421748392b1929782a6728672874297329132b29196819281b2618340734063408140714084308130a287b1656584a28461742174607483928472716270628742764260429132632132408420) = box29424_4_gram31_run64 :=
  run_from_eq row29424Orientation.signs 32 47 0xba73b753b392b762753252b1b2919281b2615261ba51a370814084308130a398a198a098a386b186a186b1658392908286728742913265b1b8919281a971a961b861843081303298a687b396a186a684617421748392b1929782a6728672874297329132b29196819281b2618340734063408140714084308130a287b1656584a28461742174607483928472716270628742764260429132632132408420 box29424_4_gram31_run0_eq (run_from_eq row29424Orientation.signs 32 15 0xba73b753b392b762753252b1b2919281b2615261ba51a370814084308130a398a198a098a386b186a186b1658392908286728742913265b1b8919281a971a961b861843081303298a687b396a186a684617421748392b1929782a6728672 box29424_4_gram31_run32_eq (box29424_4_gram31_run64_eq))

def box29424_4_gram31 : Tree 12 := .close 79 0xba73b753b392b762753252b1b2919281b2615261ba51a370814084308130a398a198a098a386b186a186b1658392908286728742913265b1b8919281a971a961b861843081303298a687b396a186a684617421748392b1929782a6728672874297329132b29196819281b2618340734063408140714084308130a287b1656584a28461742174607483928472716270628742764260429132632132408420
private theorem box29424_4_gram31_checked : box29424_4_gram31.checkToFrom row29424Orientation.signs (fun _ => false) box29424_4_gram30_left = true :=
  Tree.checkToFrom_close_eq box29424_4_gram31_run (by decide +kernel)

private def box29424_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram30_right.bind (run row29424Orientation.signs 15 0x928192309130813032989043839290829281324194808340814021408420))).map Grid.toRows)
private def box29424_4_gram32_run0 : Option (Grid 12) := box29424_4_gram32_run0Rows.map Grid.ofRows
private theorem box29424_4_gram32_run0_eq : (box29424_4_gram30_right.bind (run row29424Orientation.signs 15 0x928192309130813032989043839290829281324194808340814021408420)) = box29424_4_gram32_run0 := by decide +kernel

private theorem box29424_4_gram32_run : box29424_4_gram30_right.bind (run row29424Orientation.signs 15 0x928192309130813032989043839290829281324194808340814021408420) = box29424_4_gram32_run0 :=
  box29424_4_gram32_run0_eq

def box29424_4_gram32 : Tree 12 := .close 15 0x928192309130813032989043839290829281324194808340814021408420
private theorem box29424_4_gram32_checked : box29424_4_gram32.checkToFrom row29424Orientation.signs (fun _ => false) box29424_4_gram30_right = true :=
  Tree.checkToFrom_close_eq box29424_4_gram32_run (by decide +kernel)

def box29424_4_gram30 : Tree 12 := .split 8 0x90829281913292818340814084308130 2 4 (-130709935166918) box29424_4_gram31 box29424_4_gram32
private theorem box29424_4_gram30_checked : box29424_4_gram30.checkToFrom row29424Orientation.signs (fun _ => false) box29424_4_gram26_right = true :=
  Tree.checkToFrom_split_eq box29424_4_gram30_run box29424_4_gram30_left_eq box29424_4_gram30_right_eq box29424_4_gram31_checked box29424_4_gram32_checked

def box29424_4_gram26 : Tree 12 := .split 19 0x8472876183218140813084728372976187619731734061742174716270627642604232408420 0 8 (194407763661750) box29424_4_gram27 box29424_4_gram30
private theorem box29424_4_gram26_checked : box29424_4_gram26.checkToFrom row29424Orientation.signs (fun _ => false) box29424_4_gram25_left = true :=
  Tree.checkToFrom_split_eq box29424_4_gram26_run box29424_4_gram26_left_eq box29424_4_gram26_right_eq box29424_4_gram27_checked box29424_4_gram30_checked

private def box29424_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram25_right.bind (run row29424Orientation.signs 10 0x9082903292309082928132408130832032102140))).map Grid.toRows)
private def box29424_4_gram33_run0 : Option (Grid 12) := box29424_4_gram33_run0Rows.map Grid.ofRows
private theorem box29424_4_gram33_run0_eq : (box29424_4_gram25_right.bind (run row29424Orientation.signs 10 0x9082903292309082928132408130832032102140)) = box29424_4_gram33_run0 := by decide +kernel

private theorem box29424_4_gram33_run : box29424_4_gram25_right.bind (run row29424Orientation.signs 10 0x9082903292309082928132408130832032102140) = box29424_4_gram33_run0 :=
  box29424_4_gram33_run0_eq

def box29424_4_gram33 : Tree 12 := .close 10 0x9082903292309082928132408130832032102140
private theorem box29424_4_gram33_checked : box29424_4_gram33.checkToFrom row29424Orientation.signs (fun _ => false) box29424_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box29424_4_gram33_run (by decide +kernel)

def box29424_4_gram25 : Tree 12 := .split 3 0x968181308320 2 4 (-121076355051708) box29424_4_gram26 box29424_4_gram33
private theorem box29424_4_gram25_checked : box29424_4_gram25.checkToFrom row29424Orientation.signs (fun _ => false) box29424_4_gram19_right = true :=
  Tree.checkToFrom_split_eq box29424_4_gram25_run box29424_4_gram25_left_eq box29424_4_gram25_right_eq box29424_4_gram26_checked box29424_4_gram33_checked

def box29424_4_gram19 : Tree 12 := .split 4 0x6021617421747642 0 8 (183180464650324) box29424_4_gram20 box29424_4_gram25
private theorem box29424_4_gram19_checked : box29424_4_gram19.checkToFrom row29424Orientation.signs (fun _ => false) box29424_4_gram17_right = true :=
  Tree.checkToFrom_split_eq box29424_4_gram19_run box29424_4_gram19_left_eq box29424_4_gram19_right_eq box29424_4_gram20_checked box29424_4_gram25_checked

def box29424_4_gram17 : Tree 12 := .split 0 0x0 2 4 (-140343515282127) box29424_4_gram18 box29424_4_gram19
theorem box29424_4_gram17_checked : box29424_4_gram17.checkToFrom row29424Orientation.signs (fun _ => false) box29424_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box29424_4_gram17_run box29424_4_gram17_left_eq box29424_4_gram17_right_eq box29424_4_gram18_checked box29424_4_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
