module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27501Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27501Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27501 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27501_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27501Pattern row27501Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27501_1_start : Option (Grid 12) := box27501_1_startRows.map Grid.ofRows
private theorem box27501_1_start_eq : (some (angleStart row27501Pattern row27501Cuts (204157319045446, 204526754952379))) = box27501_1_start := by decide +kernel

private def box27501_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_1_start.bind (run row27501Orientation.signs 14 0x609521659650605165215021215073956095b375b061652150212150))).map Grid.toRows)
private def box27501_1_gram0_run0 : Option (Grid 12) := box27501_1_gram0_run0Rows.map Grid.ofRows
private theorem box27501_1_gram0_run0_eq : (box27501_1_start.bind (run row27501Orientation.signs 14 0x609521659650605165215021215073956095b375b061652150212150)) = box27501_1_gram0_run0 := by decide +kernel

private theorem box27501_1_gram0_run : box27501_1_start.bind (run row27501Orientation.signs 14 0x609521659650605165215021215073956095b375b061652150212150) = box27501_1_gram0_run0 :=
  box27501_1_gram0_run0_eq

private def box27501_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27501Orientation.signs box27501_1_gram0_run0 0 0 0 7 (99943791504578) false).map Grid.toRows)
private def box27501_1_gram0_left : Option (Grid 12) := box27501_1_gram0_leftRows.map Grid.ofRows
private theorem box27501_1_gram0_left_eq : splitChild? row27501Orientation.signs box27501_1_gram0_run0 0 0 0 7 (99943791504578) false = box27501_1_gram0_left := by decide +kernel

private def box27501_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27501Orientation.signs box27501_1_gram0_run0 0 0 0 7 (99943791504578) true).map Grid.toRows)
private def box27501_1_gram0_right : Option (Grid 12) := box27501_1_gram0_rightRows.map Grid.ofRows
private theorem box27501_1_gram0_right_eq : splitChild? row27501Orientation.signs box27501_1_gram0_run0 0 0 0 7 (99943791504578) true = box27501_1_gram0_right := by decide +kernel

private def box27501_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_1_gram0_left.bind (run row27501Orientation.signs 2 0xb0977130))).map Grid.toRows)
private def box27501_1_gram1_run0 : Option (Grid 12) := box27501_1_gram1_run0Rows.map Grid.ofRows
private theorem box27501_1_gram1_run0_eq : (box27501_1_gram0_left.bind (run row27501Orientation.signs 2 0xb0977130)) = box27501_1_gram1_run0 := by decide +kernel

private theorem box27501_1_gram1_run : box27501_1_gram0_left.bind (run row27501Orientation.signs 2 0xb0977130) = box27501_1_gram1_run0 :=
  box27501_1_gram1_run0_eq

private def box27501_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27501Orientation.signs box27501_1_gram1_run0 0 0 1 7 (-134803092391320) false).map Grid.toRows)
private def box27501_1_gram1_left : Option (Grid 12) := box27501_1_gram1_leftRows.map Grid.ofRows
private theorem box27501_1_gram1_left_eq : splitChild? row27501Orientation.signs box27501_1_gram1_run0 0 0 1 7 (-134803092391320) false = box27501_1_gram1_left := by decide +kernel

private def box27501_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27501Orientation.signs box27501_1_gram1_run0 0 0 1 7 (-134803092391320) true).map Grid.toRows)
private def box27501_1_gram1_right : Option (Grid 12) := box27501_1_gram1_rightRows.map Grid.ofRows
private theorem box27501_1_gram1_right_eq : splitChild? row27501Orientation.signs box27501_1_gram1_run0 0 0 1 7 (-134803092391320) true = box27501_1_gram1_right := by decide +kernel

private def box27501_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_1_gram1_left.bind (run row27501Orientation.signs 32 0x8162613286a121303210a6b5a1b56395b165b174617481632163965386727162763261323261632153212130321065ba73b8b486a6b56395639461749653765386a1a6218621b3216321532196502130b310321065baa2b6b186a6b5b265b16563946372a681a281862165216021435021303210b287a28721758672a7815471827132717621))).map Grid.toRows)
private def box27501_1_gram2_run0 : Option (Grid 12) := box27501_1_gram2_run0Rows.map Grid.ofRows
private theorem box27501_1_gram2_run0_eq : (box27501_1_gram1_left.bind (run row27501Orientation.signs 32 0x8162613286a121303210a6b5a1b56395b165b174617481632163965386727162763261323261632153212130321065ba73b8b486a6b56395639461749653765386a1a6218621b3216321532196502130b310321065baa2b6b186a6b5b265b16563946372a681a281862165216021435021303210b287a28721758672a7815471827132717621)) = box27501_1_gram2_run0 := by decide +kernel

private def box27501_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_1_gram2_run0.bind (run row27501Orientation.signs 32 0x8162613286a121303210a6b5a1b56395b165b174617481632163965386727162763261323261632153212130321065ba73b8b486a6b56395639461749653765386a1a6218621))).map Grid.toRows)
private def box27501_1_gram2_run32 : Option (Grid 12) := box27501_1_gram2_run32Rows.map Grid.ofRows
private theorem box27501_1_gram2_run32_eq : (box27501_1_gram2_run0.bind (run row27501Orientation.signs 32 0x8162613286a121303210a6b5a1b56395b165b174617481632163965386727162763261323261632153212130321065ba73b8b486a6b56395639461749653765386a1a6218621)) = box27501_1_gram2_run32 := by decide +kernel

private def box27501_1_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_1_gram2_run32.bind (run row27501Orientation.signs 3 0x8162613286a1))).map Grid.toRows)
private def box27501_1_gram2_run64 : Option (Grid 12) := box27501_1_gram2_run64Rows.map Grid.ofRows
private theorem box27501_1_gram2_run64_eq : (box27501_1_gram2_run32.bind (run row27501Orientation.signs 3 0x8162613286a1)) = box27501_1_gram2_run64 := by decide +kernel

private theorem box27501_1_gram2_run : box27501_1_gram1_left.bind (run row27501Orientation.signs 67 0x8162613286a121303210a6b5a1b56395b165b174617481632163965386727162763261323261632153212130321065ba73b8b486a6b56395639461749653765386a1a6218621b3216321532196502130b310321065baa2b6b186a6b5b265b16563946372a681a281862165216021435021303210b287a28721758672a7815471827132717621) = box27501_1_gram2_run64 :=
  run_from_eq row27501Orientation.signs 32 35 0x8162613286a121303210a6b5a1b56395b165b174617481632163965386727162763261323261632153212130321065ba73b8b486a6b56395639461749653765386a1a6218621b3216321532196502130b310321065baa2b6b186a6b5b265b16563946372a681a281862165216021435021303210b287a28721758672a7815471827132717621 box27501_1_gram2_run0_eq (run_from_eq row27501Orientation.signs 32 3 0x8162613286a121303210a6b5a1b56395b165b174617481632163965386727162763261323261632153212130321065ba73b8b486a6b56395639461749653765386a1a6218621 box27501_1_gram2_run32_eq (box27501_1_gram2_run64_eq))

def box27501_1_gram2 : Tree 12 := .close 67 0x8162613286a121303210a6b5a1b56395b165b174617481632163965386727162763261323261632153212130321065ba73b8b486a6b56395639461749653765386a1a6218621b3216321532196502130b310321065baa2b6b186a6b5b265b16563946372a681a281862165216021435021303210b287a28721758672a7815471827132717621
private theorem box27501_1_gram2_checked : box27501_1_gram2.checkToFrom row27501Orientation.signs (fun _ => false) box27501_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box27501_1_gram2_run (by decide +kernel)

private def box27501_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_1_gram1_right.bind (run row27501Orientation.signs 17 0x32102160a287a6b5a2b5a1b56094a7b19671827171b8b165b175917591747651a741))).map Grid.toRows)
private def box27501_1_gram3_run0 : Option (Grid 12) := box27501_1_gram3_run0Rows.map Grid.ofRows
private theorem box27501_1_gram3_run0_eq : (box27501_1_gram1_right.bind (run row27501Orientation.signs 17 0x32102160a287a6b5a2b5a1b56094a7b19671827171b8b165b175917591747651a741)) = box27501_1_gram3_run0 := by decide +kernel

private theorem box27501_1_gram3_run : box27501_1_gram1_right.bind (run row27501Orientation.signs 17 0x32102160a287a6b5a2b5a1b56094a7b19671827171b8b165b175917591747651a741) = box27501_1_gram3_run0 :=
  box27501_1_gram3_run0_eq

private def box27501_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27501Orientation.signs box27501_1_gram3_run0 0 0 0 7 (57312262867109) false).map Grid.toRows)
private def box27501_1_gram3_left : Option (Grid 12) := box27501_1_gram3_leftRows.map Grid.ofRows
private theorem box27501_1_gram3_left_eq : splitChild? row27501Orientation.signs box27501_1_gram3_run0 0 0 0 7 (57312262867109) false = box27501_1_gram3_left := by decide +kernel

private def box27501_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27501Orientation.signs box27501_1_gram3_run0 0 0 0 7 (57312262867109) true).map Grid.toRows)
private def box27501_1_gram3_right : Option (Grid 12) := box27501_1_gram3_rightRows.map Grid.ofRows
private theorem box27501_1_gram3_right_eq : splitChild? row27501Orientation.signs box27501_1_gram3_run0 0 0 0 7 (57312262867109) true = box27501_1_gram3_right := by decide +kernel

private def box27501_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_1_gram3_left.bind (run row27501Orientation.signs 32 0x329773967695639597659265659352739563965376539253763232616321532132702130321065ba73b8b397a6b563956394619496537051a6216521632153215021b370437091709650713021306320321073b8a1b5b165a281a2616521b37082702130b31080b7b097509780736352b970927032709740))).map Grid.toRows)
private def box27501_1_gram4_run0 : Option (Grid 12) := box27501_1_gram4_run0Rows.map Grid.ofRows
private theorem box27501_1_gram4_run0_eq : (box27501_1_gram3_left.bind (run row27501Orientation.signs 32 0x329773967695639597659265659352739563965376539253763232616321532132702130321065ba73b8b397a6b563956394619496537051a6216521632153215021b370437091709650713021306320321073b8a1b5b165a281a2616521b37082702130b31080b7b097509780736352b970927032709740)) = box27501_1_gram4_run0 := by decide +kernel

private def box27501_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_1_gram4_run0.bind (run row27501Orientation.signs 28 0x329773967695639597659265659352739563965376539253763232616321532132702130321065ba73b8b397a6b563956394619496537051))).map Grid.toRows)
private def box27501_1_gram4_run32 : Option (Grid 12) := box27501_1_gram4_run32Rows.map Grid.ofRows
private theorem box27501_1_gram4_run32_eq : (box27501_1_gram4_run0.bind (run row27501Orientation.signs 28 0x329773967695639597659265659352739563965376539253763232616321532132702130321065ba73b8b397a6b563956394619496537051)) = box27501_1_gram4_run32 := by decide +kernel

private theorem box27501_1_gram4_run : box27501_1_gram3_left.bind (run row27501Orientation.signs 60 0x329773967695639597659265659352739563965376539253763232616321532132702130321065ba73b8b397a6b563956394619496537051a6216521632153215021b370437091709650713021306320321073b8a1b5b165a281a2616521b37082702130b31080b7b097509780736352b970927032709740) = box27501_1_gram4_run32 :=
  run_from_eq row27501Orientation.signs 32 28 0x329773967695639597659265659352739563965376539253763232616321532132702130321065ba73b8b397a6b563956394619496537051a6216521632153215021b370437091709650713021306320321073b8a1b5b165a281a2616521b37082702130b31080b7b097509780736352b970927032709740 box27501_1_gram4_run0_eq (box27501_1_gram4_run32_eq)

def box27501_1_gram4 : Tree 12 := .close 60 0x329773967695639597659265659352739563965376539253763232616321532132702130321065ba73b8b397a6b563956394619496537051a6216521632153215021b370437091709650713021306320321073b8a1b5b165a281a2616521b37082702130b31080b7b097509780736352b970927032709740
private theorem box27501_1_gram4_checked : box27501_1_gram4.checkToFrom row27501Orientation.signs (fun _ => false) box27501_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box27501_1_gram4_run (by decide +kernel)

private def box27501_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_1_gram3_right.bind (run row27501Orientation.signs 18 0x976076209076607270629670764076206094607296707640762060946072967176407620))).map Grid.toRows)
private def box27501_1_gram5_run0 : Option (Grid 12) := box27501_1_gram5_run0Rows.map Grid.ofRows
private theorem box27501_1_gram5_run0_eq : (box27501_1_gram3_right.bind (run row27501Orientation.signs 18 0x976076209076607270629670764076206094607296707640762060946072967176407620)) = box27501_1_gram5_run0 := by decide +kernel

private theorem box27501_1_gram5_run : box27501_1_gram3_right.bind (run row27501Orientation.signs 18 0x976076209076607270629670764076206094607296707640762060946072967176407620) = box27501_1_gram5_run0 :=
  box27501_1_gram5_run0_eq

def box27501_1_gram5 : Tree 12 := .close 18 0x976076209076607270629670764076206094607296707640762060946072967176407620
private theorem box27501_1_gram5_checked : box27501_1_gram5.checkToFrom row27501Orientation.signs (fun _ => false) box27501_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box27501_1_gram5_run (by decide +kernel)

def box27501_1_gram3 : Tree 12 := .split 17 0x32102160a287a6b5a2b5a1b56094a7b19671827171b8b165b175917591747651a741 0 7 (57312262867109) box27501_1_gram4 box27501_1_gram5
private theorem box27501_1_gram3_checked : box27501_1_gram3.checkToFrom row27501Orientation.signs (fun _ => false) box27501_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box27501_1_gram3_run box27501_1_gram3_left_eq box27501_1_gram3_right_eq box27501_1_gram4_checked box27501_1_gram5_checked

def box27501_1_gram1 : Tree 12 := .split 2 0xb0977130 1 7 (-134803092391320) box27501_1_gram2 box27501_1_gram3
private theorem box27501_1_gram1_checked : box27501_1_gram1.checkToFrom row27501Orientation.signs (fun _ => false) box27501_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27501_1_gram1_run box27501_1_gram1_left_eq box27501_1_gram1_right_eq box27501_1_gram2_checked box27501_1_gram3_checked

private def box27501_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_1_gram0_right.bind (run row27501Orientation.signs 7 0x9650964060956072706265217640))).map Grid.toRows)
private def box27501_1_gram6_run0 : Option (Grid 12) := box27501_1_gram6_run0Rows.map Grid.ofRows
private theorem box27501_1_gram6_run0_eq : (box27501_1_gram0_right.bind (run row27501Orientation.signs 7 0x9650964060956072706265217640)) = box27501_1_gram6_run0 := by decide +kernel

private theorem box27501_1_gram6_run : box27501_1_gram0_right.bind (run row27501Orientation.signs 7 0x9650964060956072706265217640) = box27501_1_gram6_run0 :=
  box27501_1_gram6_run0_eq

def box27501_1_gram6 : Tree 12 := .close 7 0x9650964060956072706265217640
private theorem box27501_1_gram6_checked : box27501_1_gram6.checkToFrom row27501Orientation.signs (fun _ => false) box27501_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box27501_1_gram6_run (by decide +kernel)

def box27501_1_gram0 : Tree 12 := .split 14 0x609521659650605165215021215073956095b375b061652150212150 0 7 (99943791504578) box27501_1_gram1 box27501_1_gram6
private theorem box27501_1_gram0_checked : box27501_1_gram0.checkToFrom row27501Orientation.signs (fun _ => false) box27501_1_start = true :=
  Tree.checkToFrom_split_eq box27501_1_gram0_run box27501_1_gram0_left_eq box27501_1_gram0_right_eq box27501_1_gram1_checked box27501_1_gram6_checked

def box27501_1 : CoherenceTree 12 := .box box27501_1_gram0

theorem box27501_1_checked : box27501_1.withAngles row27501Pattern row27501Orientation.signs row27501Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27501Pattern) (s := row27501Orientation.signs) (cuts := row27501Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27501_1_gram0)
    box27501_1_start_eq box27501_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
