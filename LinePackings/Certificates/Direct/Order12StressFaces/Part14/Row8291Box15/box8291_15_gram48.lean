module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box15.Bounds

/-! # Gram checks for row 8291 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8291_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram20_right.bind (run row8291Orientation.signs 12 0x9261214090844031431080a68094a0649062604240314310))).map Grid.toRows)
private def box8291_15_gram48_run0 : Option (Grid 12) := box8291_15_gram48_run0Rows.map Grid.ofRows
private theorem box8291_15_gram48_run0_eq : (box8291_15_gram20_right.bind (run row8291Orientation.signs 12 0x9261214090844031431080a68094a0649062604240314310)) = box8291_15_gram48_run0 := by decide +kernel

private theorem box8291_15_gram48_run : box8291_15_gram20_right.bind (run row8291Orientation.signs 12 0x9261214090844031431080a68094a0649062604240314310) = box8291_15_gram48_run0 :=
  box8291_15_gram48_run0_eq

private def box8291_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram48_run0 0 0 0 6 (136842705403988) false).map Grid.toRows)
private def box8291_15_gram48_left : Option (Grid 12) := box8291_15_gram48_leftRows.map Grid.ofRows
private theorem box8291_15_gram48_left_eq : splitChild? row8291Orientation.signs box8291_15_gram48_run0 0 0 0 6 (136842705403988) false = box8291_15_gram48_left := by decide +kernel

private def box8291_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram48_run0 0 0 0 6 (136842705403988) true).map Grid.toRows)
private def box8291_15_gram48_right : Option (Grid 12) := box8291_15_gram48_rightRows.map Grid.ofRows
private theorem box8291_15_gram48_right_eq : splitChild? row8291Orientation.signs box8291_15_gram48_run0 0 0 0 6 (136842705403988) true = box8291_15_gram48_right := by decide +kernel

private def box8291_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram48_left.bind (run row8291Orientation.signs 21 0x42a5a2868290928682909286829092868290928682909286829092868290928682909286829092868290))).map Grid.toRows)
private def box8291_15_gram49_run0 : Option (Grid 12) := box8291_15_gram49_run0Rows.map Grid.ofRows
private theorem box8291_15_gram49_run0_eq : (box8291_15_gram48_left.bind (run row8291Orientation.signs 21 0x42a5a2868290928682909286829092868290928682909286829092868290928682909286829092868290)) = box8291_15_gram49_run0 := by decide +kernel

private theorem box8291_15_gram49_run : box8291_15_gram48_left.bind (run row8291Orientation.signs 21 0x42a5a2868290928682909286829092868290928682909286829092868290928682909286829092868290) = box8291_15_gram49_run0 :=
  box8291_15_gram49_run0_eq

private def box8291_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram49_run0 0 0 0 4 (98121526888837) false).map Grid.toRows)
private def box8291_15_gram49_left : Option (Grid 12) := box8291_15_gram49_leftRows.map Grid.ofRows
private theorem box8291_15_gram49_left_eq : splitChild? row8291Orientation.signs box8291_15_gram49_run0 0 0 0 4 (98121526888837) false = box8291_15_gram49_left := by decide +kernel

private def box8291_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram49_run0 0 0 0 4 (98121526888837) true).map Grid.toRows)
private def box8291_15_gram49_right : Option (Grid 12) := box8291_15_gram49_rightRows.map Grid.ofRows
private theorem box8291_15_gram49_right_eq : splitChild? row8291Orientation.signs box8291_15_gram49_run0 0 0 0 4 (98121526888837) true = box8291_15_gram49_right := by decide +kernel

private def box8291_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram49_left.bind (run row8291Orientation.signs 32 0xb387b087a286a08672b5b2a542a58294b24354a250a28062b052504287908290ba80b48075403240b387b087a286a08642a58294b24354a250a28062b0525042926187908290b48032402140b387b087a286a08642a58294b243b04350a28062b0525042926187908290b48032402140b387a286a08642a58294b243b04350a28062b052504292618790829032402140b487b387a286a08642a58294b24350a280629261879032402140a286a08642a5829480628290b487b387a28642a582949261879083402140a28642a580628290a28682949261214042a5a286829083a6a364b07370439261634021404310))).map Grid.toRows)
private def box8291_15_gram50_run0 : Option (Grid 12) := box8291_15_gram50_run0Rows.map Grid.ofRows
private theorem box8291_15_gram50_run0_eq : (box8291_15_gram49_left.bind (run row8291Orientation.signs 32 0xb387b087a286a08672b5b2a542a58294b24354a250a28062b052504287908290ba80b48075403240b387b087a286a08642a58294b24354a250a28062b0525042926187908290b48032402140b387b087a286a08642a58294b243b04350a28062b0525042926187908290b48032402140b387a286a08642a58294b243b04350a28062b052504292618790829032402140b487b387a286a08642a58294b24350a280629261879032402140a286a08642a5829480628290b487b387a28642a582949261879083402140a28642a580628290a28682949261214042a5a286829083a6a364b07370439261634021404310)) = box8291_15_gram50_run0 := by decide +kernel

private def box8291_15_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram50_run0.bind (run row8291Orientation.signs 32 0xb387b087a286a08672b5b2a542a58294b24354a250a28062b052504287908290ba80b48075403240b387b087a286a08642a58294b24354a250a28062b0525042926187908290b48032402140b387b087a286a08642a58294b243b04350a28062b0525042926187908290b48032402140b387a286a08642a58294b243b04350a28062b052504292618790829032402140b487b387a286a08642a58294b24350a280629261879032402140a286a086))).map Grid.toRows)
private def box8291_15_gram50_run32 : Option (Grid 12) := box8291_15_gram50_run32Rows.map Grid.ofRows
private theorem box8291_15_gram50_run32_eq : (box8291_15_gram50_run0.bind (run row8291Orientation.signs 32 0xb387b087a286a08672b5b2a542a58294b24354a250a28062b052504287908290ba80b48075403240b387b087a286a08642a58294b24354a250a28062b0525042926187908290b48032402140b387b087a286a08642a58294b243b04350a28062b0525042926187908290b48032402140b387a286a08642a58294b243b04350a28062b052504292618790829032402140b487b387a286a08642a58294b24350a280629261879032402140a286a086)) = box8291_15_gram50_run32 := by decide +kernel

private def box8291_15_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram50_run32.bind (run row8291Orientation.signs 32 0xb387b087a286a08672b5b2a542a58294b24354a250a28062b052504287908290ba80b48075403240b387b087a286a08642a58294b24354a250a28062b0525042926187908290b48032402140b387b087a286a08642a58294b243b04350a28062b0525042926187908290b4803240))).map Grid.toRows)
private def box8291_15_gram50_run64 : Option (Grid 12) := box8291_15_gram50_run64Rows.map Grid.ofRows
private theorem box8291_15_gram50_run64_eq : (box8291_15_gram50_run32.bind (run row8291Orientation.signs 32 0xb387b087a286a08672b5b2a542a58294b24354a250a28062b052504287908290ba80b48075403240b387b087a286a08642a58294b24354a250a28062b0525042926187908290b48032402140b387b087a286a08642a58294b243b04350a28062b0525042926187908290b4803240)) = box8291_15_gram50_run64 := by decide +kernel

private def box8291_15_gram50_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram50_run64.bind (run row8291Orientation.signs 23 0xb387b087a286a08672b5b2a542a58294b24354a250a28062b052504287908290ba80b48075403240b387b087a286))).map Grid.toRows)
private def box8291_15_gram50_run96 : Option (Grid 12) := box8291_15_gram50_run96Rows.map Grid.ofRows
private theorem box8291_15_gram50_run96_eq : (box8291_15_gram50_run64.bind (run row8291Orientation.signs 23 0xb387b087a286a08672b5b2a542a58294b24354a250a28062b052504287908290ba80b48075403240b387b087a286)) = box8291_15_gram50_run96 := by decide +kernel

private theorem box8291_15_gram50_run : box8291_15_gram49_left.bind (run row8291Orientation.signs 119 0xb387b087a286a08672b5b2a542a58294b24354a250a28062b052504287908290ba80b48075403240b387b087a286a08642a58294b24354a250a28062b0525042926187908290b48032402140b387b087a286a08642a58294b243b04350a28062b0525042926187908290b48032402140b387a286a08642a58294b243b04350a28062b052504292618790829032402140b487b387a286a08642a58294b24350a280629261879032402140a286a08642a5829480628290b487b387a28642a582949261879083402140a28642a580628290a28682949261214042a5a286829083a6a364b07370439261634021404310) = box8291_15_gram50_run96 :=
  run_from_eq row8291Orientation.signs 32 87 0xb387b087a286a08672b5b2a542a58294b24354a250a28062b052504287908290ba80b48075403240b387b087a286a08642a58294b24354a250a28062b0525042926187908290b48032402140b387b087a286a08642a58294b243b04350a28062b0525042926187908290b48032402140b387a286a08642a58294b243b04350a28062b052504292618790829032402140b487b387a286a08642a58294b24350a280629261879032402140a286a08642a5829480628290b487b387a28642a582949261879083402140a28642a580628290a28682949261214042a5a286829083a6a364b07370439261634021404310 box8291_15_gram50_run0_eq (run_from_eq row8291Orientation.signs 32 55 0xb387b087a286a08672b5b2a542a58294b24354a250a28062b052504287908290ba80b48075403240b387b087a286a08642a58294b24354a250a28062b0525042926187908290b48032402140b387b087a286a08642a58294b243b04350a28062b0525042926187908290b48032402140b387a286a08642a58294b243b04350a28062b052504292618790829032402140b487b387a286a08642a58294b24350a280629261879032402140a286a086 box8291_15_gram50_run32_eq (run_from_eq row8291Orientation.signs 32 23 0xb387b087a286a08672b5b2a542a58294b24354a250a28062b052504287908290ba80b48075403240b387b087a286a08642a58294b24354a250a28062b0525042926187908290b48032402140b387b087a286a08642a58294b243b04350a28062b0525042926187908290b4803240 box8291_15_gram50_run64_eq (box8291_15_gram50_run96_eq)))

private def box8291_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram50_run96 0 0 0 6 (126093423495280) false).map Grid.toRows)
private def box8291_15_gram50_left : Option (Grid 12) := box8291_15_gram50_leftRows.map Grid.ofRows
private theorem box8291_15_gram50_left_eq : splitChild? row8291Orientation.signs box8291_15_gram50_run96 0 0 0 6 (126093423495280) false = box8291_15_gram50_left := by decide +kernel

private def box8291_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram50_run96 0 0 0 6 (126093423495280) true).map Grid.toRows)
private def box8291_15_gram50_right : Option (Grid 12) := box8291_15_gram50_rightRows.map Grid.ofRows
private theorem box8291_15_gram50_right_eq : splitChild? row8291Orientation.signs box8291_15_gram50_run96 0 0 0 6 (126093423495280) true = box8291_15_gram50_right := by decide +kernel

private def box8291_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram50_left.bind (run row8291Orientation.signs 24 0x762076a9a7b872b870b8b0a882b7a08672b5b2a58294b2437243b0628062ba52b34287907690ba80a780b48075403240))).map Grid.toRows)
private def box8291_15_gram51_run0 : Option (Grid 12) := box8291_15_gram51_run0Rows.map Grid.ofRows
private theorem box8291_15_gram51_run0_eq : (box8291_15_gram50_left.bind (run row8291Orientation.signs 24 0x762076a9a7b872b870b8b0a882b7a08672b5b2a58294b2437243b0628062ba52b34287907690ba80a780b48075403240)) = box8291_15_gram51_run0 := by decide +kernel

private theorem box8291_15_gram51_run : box8291_15_gram50_left.bind (run row8291Orientation.signs 24 0x762076a9a7b872b870b8b0a882b7a08672b5b2a58294b2437243b0628062ba52b34287907690ba80a780b48075403240) = box8291_15_gram51_run0 :=
  box8291_15_gram51_run0_eq

def box8291_15_gram51 : Tree 12 := .close 24 0x762076a9a7b872b870b8b0a882b7a08672b5b2a58294b2437243b0628062ba52b34287907690ba80a780b48075403240
private theorem box8291_15_gram51_checked : box8291_15_gram51.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram50_left = true :=
  Tree.checkToFrom_close_eq box8291_15_gram51_run (by decide +kernel)

private def box8291_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram50_right.bind (run row8291Orientation.signs 1 0x6140))).map Grid.toRows)
private def box8291_15_gram52_run0 : Option (Grid 12) := box8291_15_gram52_run0Rows.map Grid.ofRows
private theorem box8291_15_gram52_run0_eq : (box8291_15_gram50_right.bind (run row8291Orientation.signs 1 0x6140)) = box8291_15_gram52_run0 := by decide +kernel

private theorem box8291_15_gram52_run : box8291_15_gram50_right.bind (run row8291Orientation.signs 1 0x6140) = box8291_15_gram52_run0 :=
  box8291_15_gram52_run0_eq

def box8291_15_gram52 : Tree 12 := .close 1 0x6140
private theorem box8291_15_gram52_checked : box8291_15_gram52.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram50_right = true :=
  Tree.checkToFrom_close_eq box8291_15_gram52_run (by decide +kernel)

def box8291_15_gram50 : Tree 12 := .split 119 0xb387b087a286a08672b5b2a542a58294b24354a250a28062b052504287908290ba80b48075403240b387b087a286a08642a58294b24354a250a28062b0525042926187908290b48032402140b387b087a286a08642a58294b243b04350a28062b0525042926187908290b48032402140b387a286a08642a58294b243b04350a28062b052504292618790829032402140b487b387a286a08642a58294b24350a280629261879032402140a286a08642a5829480628290b487b387a28642a582949261879083402140a28642a580628290a28682949261214042a5a286829083a6a364b07370439261634021404310 0 6 (126093423495280) box8291_15_gram51 box8291_15_gram52
private theorem box8291_15_gram50_checked : box8291_15_gram50.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram49_left = true :=
  Tree.checkToFrom_split_eq box8291_15_gram50_run box8291_15_gram50_left_eq box8291_15_gram50_right_eq box8291_15_gram51_checked box8291_15_gram52_checked

private def box8291_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram49_right.bind (run row8291Orientation.signs 1 0x6140))).map Grid.toRows)
private def box8291_15_gram53_run0 : Option (Grid 12) := box8291_15_gram53_run0Rows.map Grid.ofRows
private theorem box8291_15_gram53_run0_eq : (box8291_15_gram49_right.bind (run row8291Orientation.signs 1 0x6140)) = box8291_15_gram53_run0 := by decide +kernel

private theorem box8291_15_gram53_run : box8291_15_gram49_right.bind (run row8291Orientation.signs 1 0x6140) = box8291_15_gram53_run0 :=
  box8291_15_gram53_run0_eq

def box8291_15_gram53 : Tree 12 := .close 1 0x6140
private theorem box8291_15_gram53_checked : box8291_15_gram53.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram49_right = true :=
  Tree.checkToFrom_close_eq box8291_15_gram53_run (by decide +kernel)

def box8291_15_gram49 : Tree 12 := .split 21 0x42a5a2868290928682909286829092868290928682909286829092868290928682909286829092868290 0 4 (98121526888837) box8291_15_gram50 box8291_15_gram53
private theorem box8291_15_gram49_checked : box8291_15_gram49.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram48_left = true :=
  Tree.checkToFrom_split_eq box8291_15_gram49_run box8291_15_gram49_left_eq box8291_15_gram49_right_eq box8291_15_gram50_checked box8291_15_gram53_checked

private def box8291_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram48_right.bind (run row8291Orientation.signs 1 0x6140))).map Grid.toRows)
private def box8291_15_gram54_run0 : Option (Grid 12) := box8291_15_gram54_run0Rows.map Grid.ofRows
private theorem box8291_15_gram54_run0_eq : (box8291_15_gram48_right.bind (run row8291Orientation.signs 1 0x6140)) = box8291_15_gram54_run0 := by decide +kernel

private theorem box8291_15_gram54_run : box8291_15_gram48_right.bind (run row8291Orientation.signs 1 0x6140) = box8291_15_gram54_run0 :=
  box8291_15_gram54_run0_eq

def box8291_15_gram54 : Tree 12 := .close 1 0x6140
private theorem box8291_15_gram54_checked : box8291_15_gram54.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram48_right = true :=
  Tree.checkToFrom_close_eq box8291_15_gram54_run (by decide +kernel)

def box8291_15_gram48 : Tree 12 := .split 12 0x9261214090844031431080a68094a0649062604240314310 0 6 (136842705403988) box8291_15_gram49 box8291_15_gram54
theorem box8291_15_gram48_checked : box8291_15_gram48.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box8291_15_gram48_run box8291_15_gram48_left_eq box8291_15_gram48_right_eq box8291_15_gram49_checked box8291_15_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
