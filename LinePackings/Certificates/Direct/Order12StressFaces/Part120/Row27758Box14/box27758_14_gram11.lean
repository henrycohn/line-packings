module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box14.Bounds

/-! # Gram checks for row 27758 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_14_gram11_run : box27758_14_gram1_right.bind (run row27758Orientation.signs 0 0x0) = box27758_14_gram1_right :=
  run_from_zero row27758Orientation.signs 0 box27758_14_gram1_right

private def box27758_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram1_right 0 0 4 6 (-165176446014548) false).map Grid.toRows)
private def box27758_14_gram11_left : Option (Grid 12) := box27758_14_gram11_leftRows.map Grid.ofRows
private theorem box27758_14_gram11_left_eq : splitChild? row27758Orientation.signs box27758_14_gram1_right 0 0 4 6 (-165176446014548) false = box27758_14_gram11_left := by decide +kernel

private def box27758_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram1_right 0 0 4 6 (-165176446014548) true).map Grid.toRows)
private def box27758_14_gram11_right : Option (Grid 12) := box27758_14_gram11_rightRows.map Grid.ofRows
private theorem box27758_14_gram11_right_eq : splitChild? row27758Orientation.signs box27758_14_gram1_right 0 0 4 6 (-165176446014548) true = box27758_14_gram11_right := by decide +kernel

private def box27758_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram11_left.bind (run row27758Orientation.signs 23 0x61b8b6a8b186b1a5869586a465a4b1a461a46194a184a1548593845185bab5a4a841b4a5a46565a4a154a4656594))).map Grid.toRows)
private def box27758_14_gram12_run0 : Option (Grid 12) := box27758_14_gram12_run0Rows.map Grid.ofRows
private theorem box27758_14_gram12_run0_eq : (box27758_14_gram11_left.bind (run row27758Orientation.signs 23 0x61b8b6a8b186b1a5869586a465a4b1a461a46194a184a1548593845185bab5a4a841b4a5a46565a4a154a4656594)) = box27758_14_gram12_run0 := by decide +kernel

private theorem box27758_14_gram12_run : box27758_14_gram11_left.bind (run row27758Orientation.signs 23 0x61b8b6a8b186b1a5869586a465a4b1a461a46194a184a1548593845185bab5a4a841b4a5a46565a4a154a4656594) = box27758_14_gram12_run0 :=
  box27758_14_gram12_run0_eq

def box27758_14_gram12 : Tree 12 := .close 23 0x61b8b6a8b186b1a5869586a465a4b1a461a46194a184a1548593845185bab5a4a841b4a5a46565a4a154a4656594
private theorem box27758_14_gram12_checked : box27758_14_gram12.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram12_run (by decide +kernel)

private theorem box27758_14_gram13_run : box27758_14_gram11_right.bind (run row27758Orientation.signs 0 0x0) = box27758_14_gram11_right :=
  run_from_zero row27758Orientation.signs 0 box27758_14_gram11_right

private def box27758_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram11_right 0 0 1 9 (171265732903881) false).map Grid.toRows)
private def box27758_14_gram13_left : Option (Grid 12) := box27758_14_gram13_leftRows.map Grid.ofRows
private theorem box27758_14_gram13_left_eq : splitChild? row27758Orientation.signs box27758_14_gram11_right 0 0 1 9 (171265732903881) false = box27758_14_gram13_left := by decide +kernel

private def box27758_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram11_right 0 0 1 9 (171265732903881) true).map Grid.toRows)
private def box27758_14_gram13_right : Option (Grid 12) := box27758_14_gram13_rightRows.map Grid.ofRows
private theorem box27758_14_gram13_right_eq : splitChild? row27758Orientation.signs box27758_14_gram11_right 0 0 1 9 (171265732903881) true = box27758_14_gram13_right := by decide +kernel

private def box27758_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram13_left.bind (run row27758Orientation.signs 4 0x5341438181934391))).map Grid.toRows)
private def box27758_14_gram14_run0 : Option (Grid 12) := box27758_14_gram14_run0Rows.map Grid.ofRows
private theorem box27758_14_gram14_run0_eq : (box27758_14_gram13_left.bind (run row27758Orientation.signs 4 0x5341438181934391)) = box27758_14_gram14_run0 := by decide +kernel

private theorem box27758_14_gram14_run : box27758_14_gram13_left.bind (run row27758Orientation.signs 4 0x5341438181934391) = box27758_14_gram14_run0 :=
  box27758_14_gram14_run0_eq

private def box27758_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram14_run0 0 0 4 6 (-143099958150569) false).map Grid.toRows)
private def box27758_14_gram14_left : Option (Grid 12) := box27758_14_gram14_leftRows.map Grid.ofRows
private theorem box27758_14_gram14_left_eq : splitChild? row27758Orientation.signs box27758_14_gram14_run0 0 0 4 6 (-143099958150569) false = box27758_14_gram14_left := by decide +kernel

private def box27758_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram14_run0 0 0 4 6 (-143099958150569) true).map Grid.toRows)
private def box27758_14_gram14_right : Option (Grid 12) := box27758_14_gram14_rightRows.map Grid.ofRows
private theorem box27758_14_gram14_right_eq : splitChild? row27758Orientation.signs box27758_14_gram14_run0 0 0 4 6 (-143099958150569) true = box27758_14_gram14_right := by decide +kernel

private def box27758_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram14_left.bind (run row27758Orientation.signs 5 0xa164a154a46565946194))).map Grid.toRows)
private def box27758_14_gram15_run0 : Option (Grid 12) := box27758_14_gram15_run0Rows.map Grid.ofRows
private theorem box27758_14_gram15_run0_eq : (box27758_14_gram14_left.bind (run row27758Orientation.signs 5 0xa164a154a46565946194)) = box27758_14_gram15_run0 := by decide +kernel

private theorem box27758_14_gram15_run : box27758_14_gram14_left.bind (run row27758Orientation.signs 5 0xa164a154a46565946194) = box27758_14_gram15_run0 :=
  box27758_14_gram15_run0_eq

private def box27758_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram15_run0 0 0 1 9 (152233888484568) false).map Grid.toRows)
private def box27758_14_gram15_left : Option (Grid 12) := box27758_14_gram15_leftRows.map Grid.ofRows
private theorem box27758_14_gram15_left_eq : splitChild? row27758Orientation.signs box27758_14_gram15_run0 0 0 1 9 (152233888484568) false = box27758_14_gram15_left := by decide +kernel

private def box27758_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram15_run0 0 0 1 9 (152233888484568) true).map Grid.toRows)
private def box27758_14_gram15_right : Option (Grid 12) := box27758_14_gram15_rightRows.map Grid.ofRows
private theorem box27758_14_gram15_right_eq : splitChild? row27758Orientation.signs box27758_14_gram15_run0 0 0 1 9 (152233888484568) true = box27758_14_gram15_right := by decide +kernel

private def box27758_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram15_left.bind (run row27758Orientation.signs 16 0x85ba8593b563b671a84176415341b1a56395a465659461948493819343919541))).map Grid.toRows)
private def box27758_14_gram16_run0 : Option (Grid 12) := box27758_14_gram16_run0Rows.map Grid.ofRows
private theorem box27758_14_gram16_run0_eq : (box27758_14_gram15_left.bind (run row27758Orientation.signs 16 0x85ba8593b563b671a84176415341b1a56395a465659461948493819343919541)) = box27758_14_gram16_run0 := by decide +kernel

private theorem box27758_14_gram16_run : box27758_14_gram15_left.bind (run row27758Orientation.signs 16 0x85ba8593b563b671a84176415341b1a56395a465659461948493819343919541) = box27758_14_gram16_run0 :=
  box27758_14_gram16_run0_eq

def box27758_14_gram16 : Tree 12 := .close 16 0x85ba8593b563b671a84176415341b1a56395a465659461948493819343919541
private theorem box27758_14_gram16_checked : box27758_14_gram16.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram16_run (by decide +kernel)

private def box27758_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram15_right.bind (run row27758Orientation.signs 22 0x8541849085bab5634081b671a841764153418031b1a56395a465a16565946194849381938043439195419031))).map Grid.toRows)
private def box27758_14_gram17_run0 : Option (Grid 12) := box27758_14_gram17_run0Rows.map Grid.ofRows
private theorem box27758_14_gram17_run0_eq : (box27758_14_gram15_right.bind (run row27758Orientation.signs 22 0x8541849085bab5634081b671a841764153418031b1a56395a465a16565946194849381938043439195419031)) = box27758_14_gram17_run0 := by decide +kernel

private theorem box27758_14_gram17_run : box27758_14_gram15_right.bind (run row27758Orientation.signs 22 0x8541849085bab5634081b671a841764153418031b1a56395a465a16565946194849381938043439195419031) = box27758_14_gram17_run0 :=
  box27758_14_gram17_run0_eq

def box27758_14_gram17 : Tree 12 := .close 22 0x8541849085bab5634081b671a841764153418031b1a56395a465a16565946194849381938043439195419031
private theorem box27758_14_gram17_checked : box27758_14_gram17.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram17_run (by decide +kernel)

def box27758_14_gram15 : Tree 12 := .split 5 0xa164a154a46565946194 1 9 (152233888484568) box27758_14_gram16 box27758_14_gram17
private theorem box27758_14_gram15_checked : box27758_14_gram15.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram15_run box27758_14_gram15_left_eq box27758_14_gram15_right_eq box27758_14_gram16_checked box27758_14_gram17_checked

private theorem box27758_14_gram18_run : box27758_14_gram14_right.bind (run row27758Orientation.signs 0 0x0) = box27758_14_gram14_right :=
  run_from_zero row27758Orientation.signs 0 box27758_14_gram14_right

private def box27758_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram14_right 0 0 1 9 (152233888484568) false).map Grid.toRows)
private def box27758_14_gram18_left : Option (Grid 12) := box27758_14_gram18_leftRows.map Grid.ofRows
private theorem box27758_14_gram18_left_eq : splitChild? row27758Orientation.signs box27758_14_gram14_right 0 0 1 9 (152233888484568) false = box27758_14_gram18_left := by decide +kernel

private def box27758_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram14_right 0 0 1 9 (152233888484568) true).map Grid.toRows)
private def box27758_14_gram18_right : Option (Grid 12) := box27758_14_gram18_rightRows.map Grid.ofRows
private theorem box27758_14_gram18_right_eq : splitChild? row27758Orientation.signs box27758_14_gram14_right 0 0 1 9 (152233888484568) true = box27758_14_gram18_right := by decide +kernel

private def box27758_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram18_left.bind (run row27758Orientation.signs 20 0x70547590762097647062762060947081874176415341803140316194709481938043439150919031))).map Grid.toRows)
private def box27758_14_gram19_run0 : Option (Grid 12) := box27758_14_gram19_run0Rows.map Grid.ofRows
private theorem box27758_14_gram19_run0_eq : (box27758_14_gram18_left.bind (run row27758Orientation.signs 20 0x70547590762097647062762060947081874176415341803140316194709481938043439150919031)) = box27758_14_gram19_run0 := by decide +kernel

private theorem box27758_14_gram19_run : box27758_14_gram18_left.bind (run row27758Orientation.signs 20 0x70547590762097647062762060947081874176415341803140316194709481938043439150919031) = box27758_14_gram19_run0 :=
  box27758_14_gram19_run0_eq

private def box27758_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram19_run0 0 0 4 6 (-132061714218580) false).map Grid.toRows)
private def box27758_14_gram19_left : Option (Grid 12) := box27758_14_gram19_leftRows.map Grid.ofRows
private theorem box27758_14_gram19_left_eq : splitChild? row27758Orientation.signs box27758_14_gram19_run0 0 0 4 6 (-132061714218580) false = box27758_14_gram19_left := by decide +kernel

private def box27758_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram19_run0 0 0 4 6 (-132061714218580) true).map Grid.toRows)
private def box27758_14_gram19_right : Option (Grid 12) := box27758_14_gram19_rightRows.map Grid.ofRows
private theorem box27758_14_gram19_right_eq : splitChild? row27758Orientation.signs box27758_14_gram19_run0 0 0 4 6 (-132061714218580) true = box27758_14_gram19_right := by decide +kernel

private def box27758_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram19_left.bind (run row27758Orientation.signs 7 0x7641617076106194607270627641))).map Grid.toRows)
private def box27758_14_gram20_run0 : Option (Grid 12) := box27758_14_gram20_run0Rows.map Grid.ofRows
private theorem box27758_14_gram20_run0_eq : (box27758_14_gram19_left.bind (run row27758Orientation.signs 7 0x7641617076106194607270627641)) = box27758_14_gram20_run0 := by decide +kernel

private theorem box27758_14_gram20_run : box27758_14_gram19_left.bind (run row27758Orientation.signs 7 0x7641617076106194607270627641) = box27758_14_gram20_run0 :=
  box27758_14_gram20_run0_eq

def box27758_14_gram20 : Tree 12 := .close 7 0x7641617076106194607270627641
private theorem box27758_14_gram20_checked : box27758_14_gram20.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram20_run (by decide +kernel)

private def box27758_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram19_right.bind (run row27758Orientation.signs 28 0x85b7b563b6718741854184908710b387b1a5a165719465747364807175407620971087107310736470628741764176207194619460949764))).map Grid.toRows)
private def box27758_14_gram21_run0 : Option (Grid 12) := box27758_14_gram21_run0Rows.map Grid.ofRows
private theorem box27758_14_gram21_run0_eq : (box27758_14_gram19_right.bind (run row27758Orientation.signs 28 0x85b7b563b6718741854184908710b387b1a5a165719465747364807175407620971087107310736470628741764176207194619460949764)) = box27758_14_gram21_run0 := by decide +kernel

private theorem box27758_14_gram21_run : box27758_14_gram19_right.bind (run row27758Orientation.signs 28 0x85b7b563b6718741854184908710b387b1a5a165719465747364807175407620971087107310736470628741764176207194619460949764) = box27758_14_gram21_run0 :=
  box27758_14_gram21_run0_eq

def box27758_14_gram21 : Tree 12 := .close 28 0x85b7b563b6718741854184908710b387b1a5a165719465747364807175407620971087107310736470628741764176207194619460949764
private theorem box27758_14_gram21_checked : box27758_14_gram21.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram21_run (by decide +kernel)

def box27758_14_gram19 : Tree 12 := .split 20 0x70547590762097647062762060947081874176415341803140316194709481938043439150919031 4 6 (-132061714218580) box27758_14_gram20 box27758_14_gram21
private theorem box27758_14_gram19_checked : box27758_14_gram19.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram19_run box27758_14_gram19_left_eq box27758_14_gram19_right_eq box27758_14_gram20_checked box27758_14_gram21_checked

private def box27758_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram18_right.bind (run row27758Orientation.signs 32 0xb08382534081849052602160b3986094b98440815261854150418490b48021606094408153418490b0727081408187418031659461948493819343918091509195419031))).map Grid.toRows)
private def box27758_14_gram22_run0 : Option (Grid 12) := box27758_14_gram22_run0Rows.map Grid.ofRows
private theorem box27758_14_gram22_run0_eq : (box27758_14_gram18_right.bind (run row27758Orientation.signs 32 0xb08382534081849052602160b3986094b98440815261854150418490b48021606094408153418490b0727081408187418031659461948493819343918091509195419031)) = box27758_14_gram22_run0 := by decide +kernel

private def box27758_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram22_run0.bind (run row27758Orientation.signs 2 0xb0838253))).map Grid.toRows)
private def box27758_14_gram22_run32 : Option (Grid 12) := box27758_14_gram22_run32Rows.map Grid.ofRows
private theorem box27758_14_gram22_run32_eq : (box27758_14_gram22_run0.bind (run row27758Orientation.signs 2 0xb0838253)) = box27758_14_gram22_run32 := by decide +kernel

private theorem box27758_14_gram22_run : box27758_14_gram18_right.bind (run row27758Orientation.signs 34 0xb08382534081849052602160b3986094b98440815261854150418490b48021606094408153418490b0727081408187418031659461948493819343918091509195419031) = box27758_14_gram22_run32 :=
  run_from_eq row27758Orientation.signs 32 2 0xb08382534081849052602160b3986094b98440815261854150418490b48021606094408153418490b0727081408187418031659461948493819343918091509195419031 box27758_14_gram22_run0_eq (box27758_14_gram22_run32_eq)

private def box27758_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram22_run32 0 0 4 6 (-132061714218580) false).map Grid.toRows)
private def box27758_14_gram22_left : Option (Grid 12) := box27758_14_gram22_leftRows.map Grid.ofRows
private theorem box27758_14_gram22_left_eq : splitChild? row27758Orientation.signs box27758_14_gram22_run32 0 0 4 6 (-132061714218580) false = box27758_14_gram22_left := by decide +kernel

private def box27758_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram22_run32 0 0 4 6 (-132061714218580) true).map Grid.toRows)
private def box27758_14_gram22_right : Option (Grid 12) := box27758_14_gram22_rightRows.map Grid.ofRows
private theorem box27758_14_gram22_right_eq : splitChild? row27758Orientation.signs box27758_14_gram22_run32 0 0 4 6 (-132061714218580) true = box27758_14_gram22_right := by decide +kernel

private def box27758_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram22_left.bind (run row27758Orientation.signs 12 0x85bab563b671a8417641b1a5a465a16565946194b584a164))).map Grid.toRows)
private def box27758_14_gram23_run0 : Option (Grid 12) := box27758_14_gram23_run0Rows.map Grid.ofRows
private theorem box27758_14_gram23_run0_eq : (box27758_14_gram22_left.bind (run row27758Orientation.signs 12 0x85bab563b671a8417641b1a5a465a16565946194b584a164)) = box27758_14_gram23_run0 := by decide +kernel

private theorem box27758_14_gram23_run : box27758_14_gram22_left.bind (run row27758Orientation.signs 12 0x85bab563b671a8417641b1a5a465a16565946194b584a164) = box27758_14_gram23_run0 :=
  box27758_14_gram23_run0_eq

def box27758_14_gram23 : Tree 12 := .close 12 0x85bab563b671a8417641b1a5a465a16565946194b584a164
private theorem box27758_14_gram23_checked : box27758_14_gram23.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram23_run (by decide +kernel)

private def box27758_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram22_right.bind (run row27758Orientation.signs 32 0x8154845185bab574a8417541b480a16565747164b0727081a461874176212180a16575949764a1647164b08382617641654176212180b3986194b98482618641b480))).map Grid.toRows)
private def box27758_14_gram24_run0 : Option (Grid 12) := box27758_14_gram24_run0Rows.map Grid.ofRows
private theorem box27758_14_gram24_run0_eq : (box27758_14_gram22_right.bind (run row27758Orientation.signs 32 0x8154845185bab574a8417541b480a16565747164b0727081a461874176212180a16575949764a1647164b08382617641654176212180b3986194b98482618641b480)) = box27758_14_gram24_run0 := by decide +kernel

private def box27758_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram24_run0.bind (run row27758Orientation.signs 1 0x8154))).map Grid.toRows)
private def box27758_14_gram24_run32 : Option (Grid 12) := box27758_14_gram24_run32Rows.map Grid.ofRows
private theorem box27758_14_gram24_run32_eq : (box27758_14_gram24_run0.bind (run row27758Orientation.signs 1 0x8154)) = box27758_14_gram24_run32 := by decide +kernel

private theorem box27758_14_gram24_run : box27758_14_gram22_right.bind (run row27758Orientation.signs 33 0x8154845185bab574a8417541b480a16565747164b0727081a461874176212180a16575949764a1647164b08382617641654176212180b3986194b98482618641b480) = box27758_14_gram24_run32 :=
  run_from_eq row27758Orientation.signs 32 1 0x8154845185bab574a8417541b480a16565747164b0727081a461874176212180a16575949764a1647164b08382617641654176212180b3986194b98482618641b480 box27758_14_gram24_run0_eq (box27758_14_gram24_run32_eq)

def box27758_14_gram24 : Tree 12 := .close 33 0x8154845185bab574a8417541b480a16565747164b0727081a461874176212180a16575949764a1647164b08382617641654176212180b3986194b98482618641b480
private theorem box27758_14_gram24_checked : box27758_14_gram24.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram24_run (by decide +kernel)

def box27758_14_gram22 : Tree 12 := .split 34 0xb08382534081849052602160b3986094b98440815261854150418490b48021606094408153418490b0727081408187418031659461948493819343918091509195419031 4 6 (-132061714218580) box27758_14_gram23 box27758_14_gram24
private theorem box27758_14_gram22_checked : box27758_14_gram22.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram22_run box27758_14_gram22_left_eq box27758_14_gram22_right_eq box27758_14_gram23_checked box27758_14_gram24_checked

def box27758_14_gram18 : Tree 12 := .split 0 0x0 1 9 (152233888484568) box27758_14_gram19 box27758_14_gram22
private theorem box27758_14_gram18_checked : box27758_14_gram18.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram18_run box27758_14_gram18_left_eq box27758_14_gram18_right_eq box27758_14_gram19_checked box27758_14_gram22_checked

def box27758_14_gram14 : Tree 12 := .split 4 0x5341438181934391 4 6 (-143099958150569) box27758_14_gram15 box27758_14_gram18
private theorem box27758_14_gram14_checked : box27758_14_gram14.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram14_run box27758_14_gram14_left_eq box27758_14_gram14_right_eq box27758_14_gram15_checked box27758_14_gram18_checked

private def box27758_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram13_right.bind (run row27758Orientation.signs 7 0x4081849040818271803181938091))).map Grid.toRows)
private def box27758_14_gram25_run0 : Option (Grid 12) := box27758_14_gram25_run0Rows.map Grid.ofRows
private theorem box27758_14_gram25_run0_eq : (box27758_14_gram13_right.bind (run row27758Orientation.signs 7 0x4081849040818271803181938091)) = box27758_14_gram25_run0 := by decide +kernel

private theorem box27758_14_gram25_run : box27758_14_gram13_right.bind (run row27758Orientation.signs 7 0x4081849040818271803181938091) = box27758_14_gram25_run0 :=
  box27758_14_gram25_run0_eq

private def box27758_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram25_run0 0 0 4 6 (-143099958150569) false).map Grid.toRows)
private def box27758_14_gram25_left : Option (Grid 12) := box27758_14_gram25_leftRows.map Grid.ofRows
private theorem box27758_14_gram25_left_eq : splitChild? row27758Orientation.signs box27758_14_gram25_run0 0 0 4 6 (-143099958150569) false = box27758_14_gram25_left := by decide +kernel

private def box27758_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram25_run0 0 0 4 6 (-143099958150569) true).map Grid.toRows)
private def box27758_14_gram25_right : Option (Grid 12) := box27758_14_gram25_rightRows.map Grid.ofRows
private theorem box27758_14_gram25_right_eq : splitChild? row27758Orientation.signs box27758_14_gram25_run0 0 0 4 6 (-143099958150569) true = box27758_14_gram25_right := by decide +kernel

private def box27758_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram25_left.bind (run row27758Orientation.signs 3 0xa184a4656594))).map Grid.toRows)
private def box27758_14_gram26_run0 : Option (Grid 12) := box27758_14_gram26_run0Rows.map Grid.ofRows
private theorem box27758_14_gram26_run0_eq : (box27758_14_gram25_left.bind (run row27758Orientation.signs 3 0xa184a4656594)) = box27758_14_gram26_run0 := by decide +kernel

private theorem box27758_14_gram26_run : box27758_14_gram25_left.bind (run row27758Orientation.signs 3 0xa184a4656594) = box27758_14_gram26_run0 :=
  box27758_14_gram26_run0_eq

private def box27758_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram26_run0 0 0 1 9 (190297577323193) false).map Grid.toRows)
private def box27758_14_gram26_left : Option (Grid 12) := box27758_14_gram26_leftRows.map Grid.ofRows
private theorem box27758_14_gram26_left_eq : splitChild? row27758Orientation.signs box27758_14_gram26_run0 0 0 1 9 (190297577323193) false = box27758_14_gram26_left := by decide +kernel

private def box27758_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram26_run0 0 0 1 9 (190297577323193) true).map Grid.toRows)
private def box27758_14_gram26_right : Option (Grid 12) := box27758_14_gram26_rightRows.map Grid.ofRows
private theorem box27758_14_gram26_right_eq : splitChild? row27758Orientation.signs box27758_14_gram26_run0 0 0 1 9 (190297577323193) true = box27758_14_gram26_right := by decide +kernel

private def box27758_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram26_left.bind (run row27758Orientation.signs 32 0x418585bab563b671a841b398b1a5b1a4b984a184a154b563b671a4518541534176218490b48021606120b4a8b398b1a5b1a46094b984a184b08343814081a4518490a184b07270814081a841874180318490a465a1656594619481938093439195419031))).map Grid.toRows)
private def box27758_14_gram27_run0 : Option (Grid 12) := box27758_14_gram27_run0Rows.map Grid.ofRows
private theorem box27758_14_gram27_run0_eq : (box27758_14_gram26_left.bind (run row27758Orientation.signs 32 0x418585bab563b671a841b398b1a5b1a4b984a184a154b563b671a4518541534176218490b48021606120b4a8b398b1a5b1a46094b984a184b08343814081a4518490a184b07270814081a841874180318490a465a1656594619481938093439195419031)) = box27758_14_gram27_run0 := by decide +kernel

private def box27758_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram27_run0.bind (run row27758Orientation.signs 18 0x418585bab563b671a841b398b1a5b1a4b984a184a154b563b671a4518541534176218490))).map Grid.toRows)
private def box27758_14_gram27_run32 : Option (Grid 12) := box27758_14_gram27_run32Rows.map Grid.ofRows
private theorem box27758_14_gram27_run32_eq : (box27758_14_gram27_run0.bind (run row27758Orientation.signs 18 0x418585bab563b671a841b398b1a5b1a4b984a184a154b563b671a4518541534176218490)) = box27758_14_gram27_run32 := by decide +kernel

private theorem box27758_14_gram27_run : box27758_14_gram26_left.bind (run row27758Orientation.signs 50 0x418585bab563b671a841b398b1a5b1a4b984a184a154b563b671a4518541534176218490b48021606120b4a8b398b1a5b1a46094b984a184b08343814081a4518490a184b07270814081a841874180318490a465a1656594619481938093439195419031) = box27758_14_gram27_run32 :=
  run_from_eq row27758Orientation.signs 32 18 0x418585bab563b671a841b398b1a5b1a4b984a184a154b563b671a4518541534176218490b48021606120b4a8b398b1a5b1a46094b984a184b08343814081a4518490a184b07270814081a841874180318490a465a1656594619481938093439195419031 box27758_14_gram27_run0_eq (box27758_14_gram27_run32_eq)

def box27758_14_gram27 : Tree 12 := .close 50 0x418585bab563b671a841b398b1a5b1a4b984a184a154b563b671a4518541534176218490b48021606120b4a8b398b1a5b1a46094b984a184b08343814081a4518490a184b07270814081a841874180318490a465a1656594619481938093439195419031
private theorem box27758_14_gram27_checked : box27758_14_gram27.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram27_run (by decide +kernel)

private def box27758_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram26_right.bind (run row27758Orientation.signs 32 0xb4a8b398b1a5b1a4b984a184b083b563a451b4a8b398b984a184a451b480a184a451a184a451a184a451a184a451a184a451a1844281534182303210b4a8a485b0724381854170415041849021606120609440818271a84180317621a465a165659461948193439195419031))).map Grid.toRows)
private def box27758_14_gram28_run0 : Option (Grid 12) := box27758_14_gram28_run0Rows.map Grid.ofRows
private theorem box27758_14_gram28_run0_eq : (box27758_14_gram26_right.bind (run row27758Orientation.signs 32 0xb4a8b398b1a5b1a4b984a184b083b563a451b4a8b398b984a184a451b480a184a451a184a451a184a451a184a451a184a451a1844281534182303210b4a8a485b0724381854170415041849021606120609440818271a84180317621a465a165659461948193439195419031)) = box27758_14_gram28_run0 := by decide +kernel

private def box27758_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram28_run0.bind (run row27758Orientation.signs 22 0xb4a8b398b1a5b1a4b984a184b083b563a451b4a8b398b984a184a451b480a184a451a184a451a184a451a184))).map Grid.toRows)
private def box27758_14_gram28_run32 : Option (Grid 12) := box27758_14_gram28_run32Rows.map Grid.ofRows
private theorem box27758_14_gram28_run32_eq : (box27758_14_gram28_run0.bind (run row27758Orientation.signs 22 0xb4a8b398b1a5b1a4b984a184b083b563a451b4a8b398b984a184a451b480a184a451a184a451a184a451a184)) = box27758_14_gram28_run32 := by decide +kernel

private theorem box27758_14_gram28_run : box27758_14_gram26_right.bind (run row27758Orientation.signs 54 0xb4a8b398b1a5b1a4b984a184b083b563a451b4a8b398b984a184a451b480a184a451a184a451a184a451a184a451a184a451a1844281534182303210b4a8a485b0724381854170415041849021606120609440818271a84180317621a465a165659461948193439195419031) = box27758_14_gram28_run32 :=
  run_from_eq row27758Orientation.signs 32 22 0xb4a8b398b1a5b1a4b984a184b083b563a451b4a8b398b984a184a451b480a184a451a184a451a184a451a184a451a184a451a1844281534182303210b4a8a485b0724381854170415041849021606120609440818271a84180317621a465a165659461948193439195419031 box27758_14_gram28_run0_eq (box27758_14_gram28_run32_eq)

private def box27758_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram28_run32 0 0 4 6 (-154138202082559) false).map Grid.toRows)
private def box27758_14_gram28_left : Option (Grid 12) := box27758_14_gram28_leftRows.map Grid.ofRows
private theorem box27758_14_gram28_left_eq : splitChild? row27758Orientation.signs box27758_14_gram28_run32 0 0 4 6 (-154138202082559) false = box27758_14_gram28_left := by decide +kernel

private def box27758_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram28_run32 0 0 4 6 (-154138202082559) true).map Grid.toRows)
private def box27758_14_gram28_right : Option (Grid 12) := box27758_14_gram28_rightRows.map Grid.ofRows
private theorem box27758_14_gram28_right_eq : splitChild? row27758Orientation.signs box27758_14_gram28_run32 0 0 4 6 (-154138202082559) true = box27758_14_gram28_right := by decide +kernel

private def box27758_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram28_left.bind (run row27758Orientation.signs 28 0x908580949084805450814081845185bab563b6715361a8416120b398b1a5a165b1a47694659461946094b984a184b563b671a4516541b480))).map Grid.toRows)
private def box27758_14_gram29_run0 : Option (Grid 12) := box27758_14_gram29_run0Rows.map Grid.ofRows
private theorem box27758_14_gram29_run0_eq : (box27758_14_gram28_left.bind (run row27758Orientation.signs 28 0x908580949084805450814081845185bab563b6715361a8416120b398b1a5a165b1a47694659461946094b984a184b563b671a4516541b480)) = box27758_14_gram29_run0 := by decide +kernel

private theorem box27758_14_gram29_run : box27758_14_gram28_left.bind (run row27758Orientation.signs 28 0x908580949084805450814081845185bab563b6715361a8416120b398b1a5a165b1a47694659461946094b984a184b563b671a4516541b480) = box27758_14_gram29_run0 :=
  box27758_14_gram29_run0_eq

def box27758_14_gram29 : Tree 12 := .close 28 0x908580949084805450814081845185bab563b6715361a8416120b398b1a5a165b1a47694659461946094b984a184b563b671a4516541b480
private theorem box27758_14_gram29_checked : box27758_14_gram29.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram29_run (by decide +kernel)

private def box27758_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram28_right.bind (run row27758Orientation.signs 32 0x85bab593b983b32121303210b287b1a5b1a4a1848764b563b671326182317621b48021303210b398b1a5a485b1a4b984a184b08232618231b4802130321085baa485b083b563b082b6718261326182312180321085bab398b1a5b1a4b984a184b563b6718261823176218740823021303210b4a8b398b1a5b1a43261a451a84121806120a165659461946094b984a1848264b563b671a4518641b4804260))).map Grid.toRows)
private def box27758_14_gram30_run0 : Option (Grid 12) := box27758_14_gram30_run0Rows.map Grid.ofRows
private theorem box27758_14_gram30_run0_eq : (box27758_14_gram28_right.bind (run row27758Orientation.signs 32 0x85bab593b983b32121303210b287b1a5b1a4a1848764b563b671326182317621b48021303210b398b1a5a485b1a4b984a184b08232618231b4802130321085baa485b083b563b082b6718261326182312180321085bab398b1a5b1a4b984a184b563b6718261823176218740823021303210b4a8b398b1a5b1a43261a451a84121806120a165659461946094b984a1848264b563b671a4518641b4804260)) = box27758_14_gram30_run0 := by decide +kernel

private def box27758_14_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram30_run0.bind (run row27758Orientation.signs 32 0x85bab593b983b32121303210b287b1a5b1a4a1848764b563b671326182317621b48021303210b398b1a5a485b1a4b984a184b08232618231b4802130321085baa485b083b563b082b6718261326182312180321085bab398b1a5b1a4b984))).map Grid.toRows)
private def box27758_14_gram30_run32 : Option (Grid 12) := box27758_14_gram30_run32Rows.map Grid.ofRows
private theorem box27758_14_gram30_run32_eq : (box27758_14_gram30_run0.bind (run row27758Orientation.signs 32 0x85bab593b983b32121303210b287b1a5b1a4a1848764b563b671326182317621b48021303210b398b1a5a485b1a4b984a184b08232618231b4802130321085baa485b083b563b082b6718261326182312180321085bab398b1a5b1a4b984)) = box27758_14_gram30_run32 := by decide +kernel

private def box27758_14_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram30_run32.bind (run row27758Orientation.signs 15 0x85bab593b983b32121303210b287b1a5b1a4a1848764b563b67132618231))).map Grid.toRows)
private def box27758_14_gram30_run64 : Option (Grid 12) := box27758_14_gram30_run64Rows.map Grid.ofRows
private theorem box27758_14_gram30_run64_eq : (box27758_14_gram30_run32.bind (run row27758Orientation.signs 15 0x85bab593b983b32121303210b287b1a5b1a4a1848764b563b67132618231)) = box27758_14_gram30_run64 := by decide +kernel

private theorem box27758_14_gram30_run : box27758_14_gram28_right.bind (run row27758Orientation.signs 79 0x85bab593b983b32121303210b287b1a5b1a4a1848764b563b671326182317621b48021303210b398b1a5a485b1a4b984a184b08232618231b4802130321085baa485b083b563b082b6718261326182312180321085bab398b1a5b1a4b984a184b563b6718261823176218740823021303210b4a8b398b1a5b1a43261a451a84121806120a165659461946094b984a1848264b563b671a4518641b4804260) = box27758_14_gram30_run64 :=
  run_from_eq row27758Orientation.signs 32 47 0x85bab593b983b32121303210b287b1a5b1a4a1848764b563b671326182317621b48021303210b398b1a5a485b1a4b984a184b08232618231b4802130321085baa485b083b563b082b6718261326182312180321085bab398b1a5b1a4b984a184b563b6718261823176218740823021303210b4a8b398b1a5b1a43261a451a84121806120a165659461946094b984a1848264b563b671a4518641b4804260 box27758_14_gram30_run0_eq (run_from_eq row27758Orientation.signs 32 15 0x85bab593b983b32121303210b287b1a5b1a4a1848764b563b671326182317621b48021303210b398b1a5a485b1a4b984a184b08232618231b4802130321085baa485b083b563b082b6718261326182312180321085bab398b1a5b1a4b984 box27758_14_gram30_run32_eq (box27758_14_gram30_run64_eq))

def box27758_14_gram30 : Tree 12 := .close 79 0x85bab593b983b32121303210b287b1a5b1a4a1848764b563b671326182317621b48021303210b398b1a5a485b1a4b984a184b08232618231b4802130321085baa485b083b563b082b6718261326182312180321085bab398b1a5b1a4b984a184b563b6718261823176218740823021303210b4a8b398b1a5b1a43261a451a84121806120a165659461946094b984a1848264b563b671a4518641b4804260
private theorem box27758_14_gram30_checked : box27758_14_gram30.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram30_run (by decide +kernel)

def box27758_14_gram28 : Tree 12 := .split 54 0xb4a8b398b1a5b1a4b984a184b083b563a451b4a8b398b984a184a451b480a184a451a184a451a184a451a184a451a184a451a1844281534182303210b4a8a485b0724381854170415041849021606120609440818271a84180317621a465a165659461948193439195419031 4 6 (-154138202082559) box27758_14_gram29 box27758_14_gram30
private theorem box27758_14_gram28_checked : box27758_14_gram28.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram28_run box27758_14_gram28_left_eq box27758_14_gram28_right_eq box27758_14_gram29_checked box27758_14_gram30_checked

def box27758_14_gram26 : Tree 12 := .split 3 0xa184a4656594 1 9 (190297577323193) box27758_14_gram27 box27758_14_gram28
private theorem box27758_14_gram26_checked : box27758_14_gram26.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram26_run box27758_14_gram26_left_eq box27758_14_gram26_right_eq box27758_14_gram27_checked box27758_14_gram28_checked

private theorem box27758_14_gram31_run : box27758_14_gram25_right.bind (run row27758Orientation.signs 0 0x0) = box27758_14_gram25_right :=
  run_from_zero row27758Orientation.signs 0 box27758_14_gram25_right

private def box27758_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram25_right 0 0 1 9 (190297577323193) false).map Grid.toRows)
private def box27758_14_gram31_left : Option (Grid 12) := box27758_14_gram31_leftRows.map Grid.ofRows
private theorem box27758_14_gram31_left_eq : splitChild? row27758Orientation.signs box27758_14_gram25_right 0 0 1 9 (190297577323193) false = box27758_14_gram31_left := by decide +kernel

private def box27758_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram25_right 0 0 1 9 (190297577323193) true).map Grid.toRows)
private def box27758_14_gram31_right : Option (Grid 12) := box27758_14_gram31_rightRows.map Grid.ofRows
private theorem box27758_14_gram31_right_eq : splitChild? row27758Orientation.signs box27758_14_gram25_right 0 0 1 9 (190297577323193) true = box27758_14_gram31_right := by decide +kernel

private def box27758_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram31_left.bind (run row27758Orientation.signs 25 0xb398b9845341b4802140b0834381854184904260b3986094b98440818490b072708140818741803161948193439195419031))).map Grid.toRows)
private def box27758_14_gram32_run0 : Option (Grid 12) := box27758_14_gram32_run0Rows.map Grid.ofRows
private theorem box27758_14_gram32_run0_eq : (box27758_14_gram31_left.bind (run row27758Orientation.signs 25 0xb398b9845341b4802140b0834381854184904260b3986094b98440818490b072708140818741803161948193439195419031)) = box27758_14_gram32_run0 := by decide +kernel

private theorem box27758_14_gram32_run : box27758_14_gram31_left.bind (run row27758Orientation.signs 25 0xb398b9845341b4802140b0834381854184904260b3986094b98440818490b072708140818741803161948193439195419031) = box27758_14_gram32_run0 :=
  box27758_14_gram32_run0_eq

private def box27758_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram32_run0 0 0 4 6 (-132061714218580) false).map Grid.toRows)
private def box27758_14_gram32_left : Option (Grid 12) := box27758_14_gram32_leftRows.map Grid.ofRows
private theorem box27758_14_gram32_left_eq : splitChild? row27758Orientation.signs box27758_14_gram32_run0 0 0 4 6 (-132061714218580) false = box27758_14_gram32_left := by decide +kernel

private def box27758_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram32_run0 0 0 4 6 (-132061714218580) true).map Grid.toRows)
private def box27758_14_gram32_right : Option (Grid 12) := box27758_14_gram32_rightRows.map Grid.ofRows
private theorem box27758_14_gram32_right_eq : splitChild? row27758Orientation.signs box27758_14_gram32_run0 0 0 4 6 (-132061714218580) true = box27758_14_gram32_right := by decide +kernel

private def box27758_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram32_left.bind (run row27758Orientation.signs 32 0x80949053538150814081845185ba5084b563b671a84176212180b1a5a1847164b563b6718261a4518231762121803210b1a5a1847164b563b6718271a4618261326176212180b1a5a184b164b563b671a4618261a841864165412180a465a1656594619482644281826142608640))).map Grid.toRows)
private def box27758_14_gram33_run0 : Option (Grid 12) := box27758_14_gram33_run0Rows.map Grid.ofRows
private theorem box27758_14_gram33_run0_eq : (box27758_14_gram32_left.bind (run row27758Orientation.signs 32 0x80949053538150814081845185ba5084b563b671a84176212180b1a5a1847164b563b6718261a4518231762121803210b1a5a1847164b563b6718271a4618261326176212180b1a5a184b164b563b671a4618261a841864165412180a465a1656594619482644281826142608640)) = box27758_14_gram33_run0 := by decide +kernel

private def box27758_14_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram33_run0.bind (run row27758Orientation.signs 23 0x80949053538150814081845185ba5084b563b671a84176212180b1a5a1847164b563b6718261a451823176212180))).map Grid.toRows)
private def box27758_14_gram33_run32 : Option (Grid 12) := box27758_14_gram33_run32Rows.map Grid.ofRows
private theorem box27758_14_gram33_run32_eq : (box27758_14_gram33_run0.bind (run row27758Orientation.signs 23 0x80949053538150814081845185ba5084b563b671a84176212180b1a5a1847164b563b6718261a451823176212180)) = box27758_14_gram33_run32 := by decide +kernel

private theorem box27758_14_gram33_run : box27758_14_gram32_left.bind (run row27758Orientation.signs 55 0x80949053538150814081845185ba5084b563b671a84176212180b1a5a1847164b563b6718261a4518231762121803210b1a5a1847164b563b6718271a4618261326176212180b1a5a184b164b563b671a4618261a841864165412180a465a1656594619482644281826142608640) = box27758_14_gram33_run32 :=
  run_from_eq row27758Orientation.signs 32 23 0x80949053538150814081845185ba5084b563b671a84176212180b1a5a1847164b563b6718261a4518231762121803210b1a5a1847164b563b6718271a4618261326176212180b1a5a184b164b563b671a4618261a841864165412180a465a1656594619482644281826142608640 box27758_14_gram33_run0_eq (box27758_14_gram33_run32_eq)

def box27758_14_gram33 : Tree 12 := .close 55 0x80949053538150814081845185ba5084b563b671a84176212180b1a5a1847164b563b6718261a4518231762121803210b1a5a1847164b563b6718271a4618261326176212180b1a5a184b164b563b671a4618261a841864165412180a465a1656594619482644281826142608640
private theorem box27758_14_gram33_checked : box27758_14_gram33.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram33_run (by decide +kernel)

private def box27758_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram32_right.bind (run row27758Orientation.signs 9 0x826121808261864121806194826442818641))).map Grid.toRows)
private def box27758_14_gram34_run0 : Option (Grid 12) := box27758_14_gram34_run0Rows.map Grid.ofRows
private theorem box27758_14_gram34_run0_eq : (box27758_14_gram32_right.bind (run row27758Orientation.signs 9 0x826121808261864121806194826442818641)) = box27758_14_gram34_run0 := by decide +kernel

private theorem box27758_14_gram34_run : box27758_14_gram32_right.bind (run row27758Orientation.signs 9 0x826121808261864121806194826442818641) = box27758_14_gram34_run0 :=
  box27758_14_gram34_run0_eq

private def box27758_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram34_run0 0 0 1 9 (180781655113537) false).map Grid.toRows)
private def box27758_14_gram34_left : Option (Grid 12) := box27758_14_gram34_leftRows.map Grid.ofRows
private theorem box27758_14_gram34_left_eq : splitChild? row27758Orientation.signs box27758_14_gram34_run0 0 0 1 9 (180781655113537) false = box27758_14_gram34_left := by decide +kernel

private def box27758_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram34_run0 0 0 1 9 (180781655113537) true).map Grid.toRows)
private def box27758_14_gram34_right : Option (Grid 12) := box27758_14_gram34_rightRows.map Grid.ofRows
private theorem box27758_14_gram34_right_eq : splitChild? row27758Orientation.signs box27758_14_gram34_run0 0 0 1 9 (180781655113537) true = box27758_14_gram34_right := by decide +kernel

private def box27758_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram34_left.bind (run row27758Orientation.signs 27 0x8451849085bab5634081b671a861a841864153418031762184902180b1a5a465a1656594619471648193809343919541903176212180))).map Grid.toRows)
private def box27758_14_gram35_run0 : Option (Grid 12) := box27758_14_gram35_run0Rows.map Grid.ofRows
private theorem box27758_14_gram35_run0_eq : (box27758_14_gram34_left.bind (run row27758Orientation.signs 27 0x8451849085bab5634081b671a861a841864153418031762184902180b1a5a465a1656594619471648193809343919541903176212180)) = box27758_14_gram35_run0 := by decide +kernel

private theorem box27758_14_gram35_run : box27758_14_gram34_left.bind (run row27758Orientation.signs 27 0x8451849085bab5634081b671a861a841864153418031762184902180b1a5a465a1656594619471648193809343919541903176212180) = box27758_14_gram35_run0 :=
  box27758_14_gram35_run0_eq

def box27758_14_gram35 : Tree 12 := .close 27 0x8451849085bab5634081b671a861a841864153418031762184902180b1a5a465a1656594619471648193809343919541903176212180
private theorem box27758_14_gram35_checked : box27758_14_gram35.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram35_run (by decide +kernel)

private def box27758_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram34_right.bind (run row27758Orientation.signs 17 0x85bab563b671a861a841864153417621b1a5a465a165659463946194b18443919541))).map Grid.toRows)
private def box27758_14_gram36_run0 : Option (Grid 12) := box27758_14_gram36_run0Rows.map Grid.ofRows
private theorem box27758_14_gram36_run0_eq : (box27758_14_gram34_right.bind (run row27758Orientation.signs 17 0x85bab563b671a861a841864153417621b1a5a465a165659463946194b18443919541)) = box27758_14_gram36_run0 := by decide +kernel

private theorem box27758_14_gram36_run : box27758_14_gram34_right.bind (run row27758Orientation.signs 17 0x85bab563b671a861a841864153417621b1a5a465a165659463946194b18443919541) = box27758_14_gram36_run0 :=
  box27758_14_gram36_run0_eq

def box27758_14_gram36 : Tree 12 := .close 17 0x85bab563b671a861a841864153417621b1a5a465a165659463946194b18443919541
private theorem box27758_14_gram36_checked : box27758_14_gram36.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram36_run (by decide +kernel)

def box27758_14_gram34 : Tree 12 := .split 9 0x826121808261864121806194826442818641 1 9 (180781655113537) box27758_14_gram35 box27758_14_gram36
private theorem box27758_14_gram34_checked : box27758_14_gram34.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram34_run box27758_14_gram34_left_eq box27758_14_gram34_right_eq box27758_14_gram35_checked box27758_14_gram36_checked

def box27758_14_gram32 : Tree 12 := .split 25 0xb398b9845341b4802140b0834381854184904260b3986094b98440818490b072708140818741803161948193439195419031 4 6 (-132061714218580) box27758_14_gram33 box27758_14_gram34
private theorem box27758_14_gram32_checked : box27758_14_gram32.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram31_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram32_run box27758_14_gram32_left_eq box27758_14_gram32_right_eq box27758_14_gram33_checked box27758_14_gram34_checked

private def box27758_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram31_right.bind (run row27758Orientation.signs 16 0x21408541534184906094b0834381408180318490619481938093439195419031))).map Grid.toRows)
private def box27758_14_gram37_run0 : Option (Grid 12) := box27758_14_gram37_run0Rows.map Grid.ofRows
private theorem box27758_14_gram37_run0_eq : (box27758_14_gram31_right.bind (run row27758Orientation.signs 16 0x21408541534184906094b0834381408180318490619481938093439195419031)) = box27758_14_gram37_run0 := by decide +kernel

private theorem box27758_14_gram37_run : box27758_14_gram31_right.bind (run row27758Orientation.signs 16 0x21408541534184906094b0834381408180318490619481938093439195419031) = box27758_14_gram37_run0 :=
  box27758_14_gram37_run0_eq

private def box27758_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram37_run0 0 0 4 6 (-132061714218580) false).map Grid.toRows)
private def box27758_14_gram37_left : Option (Grid 12) := box27758_14_gram37_leftRows.map Grid.ofRows
private theorem box27758_14_gram37_left_eq : splitChild? row27758Orientation.signs box27758_14_gram37_run0 0 0 4 6 (-132061714218580) false = box27758_14_gram37_left := by decide +kernel

private def box27758_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram37_run0 0 0 4 6 (-132061714218580) true).map Grid.toRows)
private def box27758_14_gram37_right : Option (Grid 12) := box27758_14_gram37_rightRows.map Grid.ofRows
private theorem box27758_14_gram37_right_eq : splitChild? row27758Orientation.signs box27758_14_gram37_run0 0 0 4 6 (-132061714218580) true = box27758_14_gram37_right := by decide +kernel

private def box27758_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram37_left.bind (run row27758Orientation.signs 32 0x8154845185bab593b980b398b083b08282618231b98021803210b398b287b984b08282618231b48021803210b083b0828261823121803210b398b98482618231218032108261a8418231218082303210a184826132612180a465a1656594619482644281826142608640))).map Grid.toRows)
private def box27758_14_gram38_run0 : Option (Grid 12) := box27758_14_gram38_run0Rows.map Grid.ofRows
private theorem box27758_14_gram38_run0_eq : (box27758_14_gram37_left.bind (run row27758Orientation.signs 32 0x8154845185bab593b980b398b083b08282618231b98021803210b398b287b984b08282618231b48021803210b083b0828261823121803210b398b98482618231218032108261a8418231218082303210a184826132612180a465a1656594619482644281826142608640)) = box27758_14_gram38_run0 := by decide +kernel

private def box27758_14_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram38_run0.bind (run row27758Orientation.signs 21 0x8154845185bab593b980b398b083b08282618231b98021803210b398b287b984b08282618231b4802180))).map Grid.toRows)
private def box27758_14_gram38_run32 : Option (Grid 12) := box27758_14_gram38_run32Rows.map Grid.ofRows
private theorem box27758_14_gram38_run32_eq : (box27758_14_gram38_run0.bind (run row27758Orientation.signs 21 0x8154845185bab593b980b398b083b08282618231b98021803210b398b287b984b08282618231b4802180)) = box27758_14_gram38_run32 := by decide +kernel

private theorem box27758_14_gram38_run : box27758_14_gram37_left.bind (run row27758Orientation.signs 53 0x8154845185bab593b980b398b083b08282618231b98021803210b398b287b984b08282618231b48021803210b083b0828261823121803210b398b98482618231218032108261a8418231218082303210a184826132612180a465a1656594619482644281826142608640) = box27758_14_gram38_run32 :=
  run_from_eq row27758Orientation.signs 32 21 0x8154845185bab593b980b398b083b08282618231b98021803210b398b287b984b08282618231b48021803210b083b0828261823121803210b398b98482618231218032108261a8418231218082303210a184826132612180a465a1656594619482644281826142608640 box27758_14_gram38_run0_eq (box27758_14_gram38_run32_eq)

def box27758_14_gram38 : Tree 12 := .close 53 0x8154845185bab593b980b398b083b08282618231b98021803210b398b287b984b08282618231b48021803210b083b0828261823121803210b398b98482618231218032108261a8418231218082303210a184826132612180a465a1656594619482644281826142608640
private theorem box27758_14_gram38_checked : box27758_14_gram38.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram37_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram38_run (by decide +kernel)

private def box27758_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram37_right.bind (run row27758Orientation.signs 32 0x90858094908450814081845185ba5084b5935381b98085bab398b593b083b08282618231b98021803210b398b2878764b083b082826182317621b98021803210b398b287b984b083b08282618231b48021803210b398b287b984b083b08282618231b48021803210b398b9848764b082826182317621b480218032108261a84186412180a465a1656594619482644281826186414260))).map Grid.toRows)
private def box27758_14_gram39_run0 : Option (Grid 12) := box27758_14_gram39_run0Rows.map Grid.ofRows
private theorem box27758_14_gram39_run0_eq : (box27758_14_gram37_right.bind (run row27758Orientation.signs 32 0x90858094908450814081845185ba5084b5935381b98085bab398b593b083b08282618231b98021803210b398b2878764b083b082826182317621b98021803210b398b287b984b083b08282618231b48021803210b398b287b984b083b08282618231b48021803210b398b9848764b082826182317621b480218032108261a84186412180a465a1656594619482644281826186414260)) = box27758_14_gram39_run0 := by decide +kernel

private def box27758_14_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram39_run0.bind (run row27758Orientation.signs 32 0x90858094908450814081845185ba5084b5935381b98085bab398b593b083b08282618231b98021803210b398b2878764b083b082826182317621b98021803210b398b287b984b083b08282618231b48021803210b398))).map Grid.toRows)
private def box27758_14_gram39_run32 : Option (Grid 12) := box27758_14_gram39_run32Rows.map Grid.ofRows
private theorem box27758_14_gram39_run32_eq : (box27758_14_gram39_run0.bind (run row27758Orientation.signs 32 0x90858094908450814081845185ba5084b5935381b98085bab398b593b083b08282618231b98021803210b398b2878764b083b082826182317621b98021803210b398b287b984b083b08282618231b48021803210b398)) = box27758_14_gram39_run32 := by decide +kernel

private def box27758_14_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram39_run32.bind (run row27758Orientation.signs 11 0x90858094908450814081845185ba5084b5935381b980))).map Grid.toRows)
private def box27758_14_gram39_run64 : Option (Grid 12) := box27758_14_gram39_run64Rows.map Grid.ofRows
private theorem box27758_14_gram39_run64_eq : (box27758_14_gram39_run32.bind (run row27758Orientation.signs 11 0x90858094908450814081845185ba5084b5935381b980)) = box27758_14_gram39_run64 := by decide +kernel

private theorem box27758_14_gram39_run : box27758_14_gram37_right.bind (run row27758Orientation.signs 75 0x90858094908450814081845185ba5084b5935381b98085bab398b593b083b08282618231b98021803210b398b2878764b083b082826182317621b98021803210b398b287b984b083b08282618231b48021803210b398b287b984b083b08282618231b48021803210b398b9848764b082826182317621b480218032108261a84186412180a465a1656594619482644281826186414260) = box27758_14_gram39_run64 :=
  run_from_eq row27758Orientation.signs 32 43 0x90858094908450814081845185ba5084b5935381b98085bab398b593b083b08282618231b98021803210b398b2878764b083b082826182317621b98021803210b398b287b984b083b08282618231b48021803210b398b287b984b083b08282618231b48021803210b398b9848764b082826182317621b480218032108261a84186412180a465a1656594619482644281826186414260 box27758_14_gram39_run0_eq (run_from_eq row27758Orientation.signs 32 11 0x90858094908450814081845185ba5084b5935381b98085bab398b593b083b08282618231b98021803210b398b2878764b083b082826182317621b98021803210b398b287b984b083b08282618231b48021803210b398 box27758_14_gram39_run32_eq (box27758_14_gram39_run64_eq))

def box27758_14_gram39 : Tree 12 := .close 75 0x90858094908450814081845185ba5084b5935381b98085bab398b593b083b08282618231b98021803210b398b2878764b083b082826182317621b98021803210b398b287b984b083b08282618231b48021803210b398b287b984b083b08282618231b48021803210b398b9848764b082826182317621b480218032108261a84186412180a465a1656594619482644281826186414260
private theorem box27758_14_gram39_checked : box27758_14_gram39.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram37_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram39_run (by decide +kernel)

def box27758_14_gram37 : Tree 12 := .split 16 0x21408541534184906094b0834381408180318490619481938093439195419031 4 6 (-132061714218580) box27758_14_gram38 box27758_14_gram39
private theorem box27758_14_gram37_checked : box27758_14_gram37.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram31_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram37_run box27758_14_gram37_left_eq box27758_14_gram37_right_eq box27758_14_gram38_checked box27758_14_gram39_checked

def box27758_14_gram31 : Tree 12 := .split 0 0x0 1 9 (190297577323193) box27758_14_gram32 box27758_14_gram37
private theorem box27758_14_gram31_checked : box27758_14_gram31.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram31_run box27758_14_gram31_left_eq box27758_14_gram31_right_eq box27758_14_gram32_checked box27758_14_gram37_checked

def box27758_14_gram25 : Tree 12 := .split 7 0x4081849040818271803181938091 4 6 (-143099958150569) box27758_14_gram26 box27758_14_gram31
private theorem box27758_14_gram25_checked : box27758_14_gram25.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram25_run box27758_14_gram25_left_eq box27758_14_gram25_right_eq box27758_14_gram26_checked box27758_14_gram31_checked

def box27758_14_gram13 : Tree 12 := .split 0 0x0 1 9 (171265732903881) box27758_14_gram14 box27758_14_gram25
private theorem box27758_14_gram13_checked : box27758_14_gram13.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram13_run box27758_14_gram13_left_eq box27758_14_gram13_right_eq box27758_14_gram14_checked box27758_14_gram25_checked

def box27758_14_gram11 : Tree 12 := .split 0 0x0 4 6 (-165176446014548) box27758_14_gram12 box27758_14_gram13
theorem box27758_14_gram11_checked : box27758_14_gram11.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram11_run box27758_14_gram11_left_eq box27758_14_gram11_right_eq box27758_14_gram12_checked box27758_14_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
