module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box14.Bounds

/-! # Gram checks for row 8291 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8291_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram18_right.bind (run row8291Orientation.signs 26 0x928682909286829092868290928682909286829092868290928682909261214090844031431080a68094a0649062604240314310))).map Grid.toRows)
private def box8291_14_gram36_run0 : Option (Grid 12) := box8291_14_gram36_run0Rows.map Grid.ofRows
private theorem box8291_14_gram36_run0_eq : (box8291_14_gram18_right.bind (run row8291Orientation.signs 26 0x928682909286829092868290928682909286829092868290928682909261214090844031431080a68094a0649062604240314310)) = box8291_14_gram36_run0 := by decide +kernel

private theorem box8291_14_gram36_run : box8291_14_gram18_right.bind (run row8291Orientation.signs 26 0x928682909286829092868290928682909286829092868290928682909261214090844031431080a68094a0649062604240314310) = box8291_14_gram36_run0 :=
  box8291_14_gram36_run0_eq

private def box8291_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram36_run0 0 0 0 6 (139288590054224) false).map Grid.toRows)
private def box8291_14_gram36_left : Option (Grid 12) := box8291_14_gram36_leftRows.map Grid.ofRows
private theorem box8291_14_gram36_left_eq : splitChild? row8291Orientation.signs box8291_14_gram36_run0 0 0 0 6 (139288590054224) false = box8291_14_gram36_left := by decide +kernel

private def box8291_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram36_run0 0 0 0 6 (139288590054224) true).map Grid.toRows)
private def box8291_14_gram36_right : Option (Grid 12) := box8291_14_gram36_rightRows.map Grid.ofRows
private theorem box8291_14_gram36_right_eq : splitChild? row8291Orientation.signs box8291_14_gram36_run0 0 0 0 6 (139288590054224) true = box8291_14_gram36_right := by decide +kernel

private def box8291_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram36_left.bind (run row8291Orientation.signs 23 0x42a5a286829092868290928682909286829092868290928682909286829092868290928682909286829092868290))).map Grid.toRows)
private def box8291_14_gram37_run0 : Option (Grid 12) := box8291_14_gram37_run0Rows.map Grid.ofRows
private theorem box8291_14_gram37_run0_eq : (box8291_14_gram36_left.bind (run row8291Orientation.signs 23 0x42a5a286829092868290928682909286829092868290928682909286829092868290928682909286829092868290)) = box8291_14_gram37_run0 := by decide +kernel

private theorem box8291_14_gram37_run : box8291_14_gram36_left.bind (run row8291Orientation.signs 23 0x42a5a286829092868290928682909286829092868290928682909286829092868290928682909286829092868290) = box8291_14_gram37_run0 :=
  box8291_14_gram37_run0_eq

private def box8291_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram37_run0 0 0 0 4 (97436267511509) false).map Grid.toRows)
private def box8291_14_gram37_left : Option (Grid 12) := box8291_14_gram37_leftRows.map Grid.ofRows
private theorem box8291_14_gram37_left_eq : splitChild? row8291Orientation.signs box8291_14_gram37_run0 0 0 0 4 (97436267511509) false = box8291_14_gram37_left := by decide +kernel

private def box8291_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram37_run0 0 0 0 4 (97436267511509) true).map Grid.toRows)
private def box8291_14_gram37_right : Option (Grid 12) := box8291_14_gram37_rightRows.map Grid.ofRows
private theorem box8291_14_gram37_right_eq : splitChild? row8291Orientation.signs box8291_14_gram37_run0 0 0 0 4 (97436267511509) true = box8291_14_gram37_right := by decide +kernel

private def box8291_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram37_left.bind (run row8291Orientation.signs 32 0x80b7b072b0428790b480908672b5b2a542a5b24372438062b052ba80b48075403240b387b087a286a08672b542a58294b04354a250a28062b05250428790a286a08642a58294b24350a280623240b487b3878296a286a08642a582948062926187907540834021408296a28642a5829454a28062926121408296a28642a5829492612140a28642a583a68296a2868294a364b07370439261634021404310))).map Grid.toRows)
private def box8291_14_gram38_run0 : Option (Grid 12) := box8291_14_gram38_run0Rows.map Grid.ofRows
private theorem box8291_14_gram38_run0_eq : (box8291_14_gram37_left.bind (run row8291Orientation.signs 32 0x80b7b072b0428790b480908672b5b2a542a5b24372438062b052ba80b48075403240b387b087a286a08672b542a58294b04354a250a28062b05250428790a286a08642a58294b24350a280623240b487b3878296a286a08642a582948062926187907540834021408296a28642a5829454a28062926121408296a28642a5829492612140a28642a583a68296a2868294a364b07370439261634021404310)) = box8291_14_gram38_run0 := by decide +kernel

private def box8291_14_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram38_run0.bind (run row8291Orientation.signs 32 0x80b7b072b0428790b480908672b5b2a542a5b24372438062b052ba80b48075403240b387b087a286a08672b542a58294b04354a250a28062b05250428790a286a08642a58294b24350a280623240b487b3878296a286a08642a582948062))).map Grid.toRows)
private def box8291_14_gram38_run32 : Option (Grid 12) := box8291_14_gram38_run32Rows.map Grid.ofRows
private theorem box8291_14_gram38_run32_eq : (box8291_14_gram38_run0.bind (run row8291Orientation.signs 32 0x80b7b072b0428790b480908672b5b2a542a5b24372438062b052ba80b48075403240b387b087a286a08672b542a58294b04354a250a28062b05250428790a286a08642a58294b24350a280623240b487b3878296a286a08642a582948062)) = box8291_14_gram38_run32 := by decide +kernel

private def box8291_14_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram38_run32.bind (run row8291Orientation.signs 15 0x80b7b072b0428790b480908672b5b2a542a5b24372438062b052ba80b480))).map Grid.toRows)
private def box8291_14_gram38_run64 : Option (Grid 12) := box8291_14_gram38_run64Rows.map Grid.ofRows
private theorem box8291_14_gram38_run64_eq : (box8291_14_gram38_run32.bind (run row8291Orientation.signs 15 0x80b7b072b0428790b480908672b5b2a542a5b24372438062b052ba80b480)) = box8291_14_gram38_run64 := by decide +kernel

private theorem box8291_14_gram38_run : box8291_14_gram37_left.bind (run row8291Orientation.signs 79 0x80b7b072b0428790b480908672b5b2a542a5b24372438062b052ba80b48075403240b387b087a286a08672b542a58294b04354a250a28062b05250428790a286a08642a58294b24350a280623240b487b3878296a286a08642a582948062926187907540834021408296a28642a5829454a28062926121408296a28642a5829492612140a28642a583a68296a2868294a364b07370439261634021404310) = box8291_14_gram38_run64 :=
  run_from_eq row8291Orientation.signs 32 47 0x80b7b072b0428790b480908672b5b2a542a5b24372438062b052ba80b48075403240b387b087a286a08672b542a58294b04354a250a28062b05250428790a286a08642a58294b24350a280623240b487b3878296a286a08642a582948062926187907540834021408296a28642a5829454a28062926121408296a28642a5829492612140a28642a583a68296a2868294a364b07370439261634021404310 box8291_14_gram38_run0_eq (run_from_eq row8291Orientation.signs 32 15 0x80b7b072b0428790b480908672b5b2a542a5b24372438062b052ba80b48075403240b387b087a286a08672b542a58294b04354a250a28062b05250428790a286a08642a58294b24350a280623240b487b3878296a286a08642a582948062 box8291_14_gram38_run32_eq (box8291_14_gram38_run64_eq))

def box8291_14_gram38 : Tree 12 := .close 79 0x80b7b072b0428790b480908672b5b2a542a5b24372438062b052ba80b48075403240b387b087a286a08672b542a58294b04354a250a28062b05250428790a286a08642a58294b24350a280623240b487b3878296a286a08642a582948062926187907540834021408296a28642a5829454a28062926121408296a28642a5829492612140a28642a583a68296a2868294a364b07370439261634021404310
private theorem box8291_14_gram38_checked : box8291_14_gram38.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram37_left = true :=
  Tree.checkToFrom_close_eq box8291_14_gram38_run (by decide +kernel)

private def box8291_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram37_right.bind (run row8291Orientation.signs 1 0x6140))).map Grid.toRows)
private def box8291_14_gram39_run0 : Option (Grid 12) := box8291_14_gram39_run0Rows.map Grid.ofRows
private theorem box8291_14_gram39_run0_eq : (box8291_14_gram37_right.bind (run row8291Orientation.signs 1 0x6140)) = box8291_14_gram39_run0 := by decide +kernel

private theorem box8291_14_gram39_run : box8291_14_gram37_right.bind (run row8291Orientation.signs 1 0x6140) = box8291_14_gram39_run0 :=
  box8291_14_gram39_run0_eq

def box8291_14_gram39 : Tree 12 := .close 1 0x6140
private theorem box8291_14_gram39_checked : box8291_14_gram39.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram37_right = true :=
  Tree.checkToFrom_close_eq box8291_14_gram39_run (by decide +kernel)

def box8291_14_gram37 : Tree 12 := .split 23 0x42a5a286829092868290928682909286829092868290928682909286829092868290928682909286829092868290 0 4 (97436267511509) box8291_14_gram38 box8291_14_gram39
private theorem box8291_14_gram37_checked : box8291_14_gram37.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram36_left = true :=
  Tree.checkToFrom_split_eq box8291_14_gram37_run box8291_14_gram37_left_eq box8291_14_gram37_right_eq box8291_14_gram38_checked box8291_14_gram39_checked

private def box8291_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram36_right.bind (run row8291Orientation.signs 1 0x6140))).map Grid.toRows)
private def box8291_14_gram40_run0 : Option (Grid 12) := box8291_14_gram40_run0Rows.map Grid.ofRows
private theorem box8291_14_gram40_run0_eq : (box8291_14_gram36_right.bind (run row8291Orientation.signs 1 0x6140)) = box8291_14_gram40_run0 := by decide +kernel

private theorem box8291_14_gram40_run : box8291_14_gram36_right.bind (run row8291Orientation.signs 1 0x6140) = box8291_14_gram40_run0 :=
  box8291_14_gram40_run0_eq

def box8291_14_gram40 : Tree 12 := .close 1 0x6140
private theorem box8291_14_gram40_checked : box8291_14_gram40.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box8291_14_gram40_run (by decide +kernel)

def box8291_14_gram36 : Tree 12 := .split 26 0x928682909286829092868290928682909286829092868290928682909261214090844031431080a68094a0649062604240314310 0 6 (139288590054224) box8291_14_gram37 box8291_14_gram40
theorem box8291_14_gram36_checked : box8291_14_gram36.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box8291_14_gram36_run box8291_14_gram36_left_eq box8291_14_gram36_right_eq box8291_14_gram37_checked box8291_14_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
