module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.Bounds

/-! # Gram checks for row 19941 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_20_gram251_run : box19941_20_gram215_right.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram215_right :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram215_right

private def box19941_20_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram215_right 0 0 1 11 (93128684350646) false).map Grid.toRows)
private def box19941_20_gram251_left : Option (Grid 12) := box19941_20_gram251_leftRows.map Grid.ofRows
private theorem box19941_20_gram251_left_eq : splitChild? row19941Orientation.signs box19941_20_gram215_right 0 0 1 11 (93128684350646) false = box19941_20_gram251_left := by decide +kernel

private def box19941_20_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram215_right 0 0 1 11 (93128684350646) true).map Grid.toRows)
private def box19941_20_gram251_right : Option (Grid 12) := box19941_20_gram251_rightRows.map Grid.ofRows
private theorem box19941_20_gram251_right_eq : splitChild? row19941Orientation.signs box19941_20_gram215_right 0 0 1 11 (93128684350646) true = box19941_20_gram251_right := by decide +kernel

private def box19941_20_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram251_left.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_20_gram252_run0 : Option (Grid 12) := box19941_20_gram252_run0Rows.map Grid.ofRows
private theorem box19941_20_gram252_run0_eq : (box19941_20_gram251_left.bind (run row19941Orientation.signs 1 0xb251)) = box19941_20_gram252_run0 := by decide +kernel

private theorem box19941_20_gram252_run : box19941_20_gram251_left.bind (run row19941Orientation.signs 1 0xb251) = box19941_20_gram252_run0 :=
  box19941_20_gram252_run0_eq

private def box19941_20_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram252_run0 0 0 3 11 (-93128684350647) false).map Grid.toRows)
private def box19941_20_gram252_left : Option (Grid 12) := box19941_20_gram252_leftRows.map Grid.ofRows
private theorem box19941_20_gram252_left_eq : splitChild? row19941Orientation.signs box19941_20_gram252_run0 0 0 3 11 (-93128684350647) false = box19941_20_gram252_left := by decide +kernel

private def box19941_20_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram252_run0 0 0 3 11 (-93128684350647) true).map Grid.toRows)
private def box19941_20_gram252_right : Option (Grid 12) := box19941_20_gram252_rightRows.map Grid.ofRows
private theorem box19941_20_gram252_right_eq : splitChild? row19941Orientation.signs box19941_20_gram252_run0 0 0 3 11 (-93128684350647) true = box19941_20_gram252_right := by decide +kernel

private def box19941_20_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram252_left.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_20_gram253_run0 : Option (Grid 12) := box19941_20_gram253_run0Rows.map Grid.ofRows
private theorem box19941_20_gram253_run0_eq : (box19941_20_gram252_left.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_20_gram253_run0 := by decide +kernel

private theorem box19941_20_gram253_run : box19941_20_gram252_left.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_20_gram253_run0 :=
  box19941_20_gram253_run0_eq

private def box19941_20_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram253_run0 0 0 4 11 (93128684350646) false).map Grid.toRows)
private def box19941_20_gram253_left : Option (Grid 12) := box19941_20_gram253_leftRows.map Grid.ofRows
private theorem box19941_20_gram253_left_eq : splitChild? row19941Orientation.signs box19941_20_gram253_run0 0 0 4 11 (93128684350646) false = box19941_20_gram253_left := by decide +kernel

private def box19941_20_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram253_run0 0 0 4 11 (93128684350646) true).map Grid.toRows)
private def box19941_20_gram253_right : Option (Grid 12) := box19941_20_gram253_rightRows.map Grid.ofRows
private theorem box19941_20_gram253_right_eq : splitChild? row19941Orientation.signs box19941_20_gram253_run0 0 0 4 11 (93128684350646) true = box19941_20_gram253_right := by decide +kernel

private def box19941_20_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram253_left.bind (run row19941Orientation.signs 3 0x75baa5b454b1))).map Grid.toRows)
private def box19941_20_gram254_run0 : Option (Grid 12) := box19941_20_gram254_run0Rows.map Grid.ofRows
private theorem box19941_20_gram254_run0_eq : (box19941_20_gram253_left.bind (run row19941Orientation.signs 3 0x75baa5b454b1)) = box19941_20_gram254_run0 := by decide +kernel

private theorem box19941_20_gram254_run : box19941_20_gram253_left.bind (run row19941Orientation.signs 3 0x75baa5b454b1) = box19941_20_gram254_run0 :=
  box19941_20_gram254_run0_eq

private def box19941_20_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram254_run0 0 0 1 11 (81674856769580) false).map Grid.toRows)
private def box19941_20_gram254_left : Option (Grid 12) := box19941_20_gram254_leftRows.map Grid.ofRows
private theorem box19941_20_gram254_left_eq : splitChild? row19941Orientation.signs box19941_20_gram254_run0 0 0 1 11 (81674856769580) false = box19941_20_gram254_left := by decide +kernel

private def box19941_20_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram254_run0 0 0 1 11 (81674856769580) true).map Grid.toRows)
private def box19941_20_gram254_right : Option (Grid 12) := box19941_20_gram254_rightRows.map Grid.ofRows
private theorem box19941_20_gram254_right_eq : splitChild? row19941Orientation.signs box19941_20_gram254_run0 0 0 1 11 (81674856769580) true = box19941_20_gram254_right := by decide +kernel

private def box19941_20_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram254_left.bind (run row19941Orientation.signs 17 0xba71b7a1b74174ba71bab75475ba74bab754a5b175ba74baa5b4a1b4b75474b154b1))).map Grid.toRows)
private def box19941_20_gram255_run0 : Option (Grid 12) := box19941_20_gram255_run0Rows.map Grid.ofRows
private theorem box19941_20_gram255_run0_eq : (box19941_20_gram254_left.bind (run row19941Orientation.signs 17 0xba71b7a1b74174ba71bab75475ba74bab754a5b175ba74baa5b4a1b4b75474b154b1)) = box19941_20_gram255_run0 := by decide +kernel

private theorem box19941_20_gram255_run : box19941_20_gram254_left.bind (run row19941Orientation.signs 17 0xba71b7a1b74174ba71bab75475ba74bab754a5b175ba74baa5b4a1b4b75474b154b1) = box19941_20_gram255_run0 :=
  box19941_20_gram255_run0_eq

def box19941_20_gram255 : Tree 12 := .close 17 0xba71b7a1b74174ba71bab75475ba74bab754a5b175ba74baa5b4a1b4b75474b154b1
private theorem box19941_20_gram255_checked : box19941_20_gram255.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram254_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram255_run (by decide +kernel)

private def box19941_20_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram254_right.bind (run row19941Orientation.signs 32 0xa096a076a67575b4a0949074a96490626532a6b174b164b1a97192719761904163b06370612074ba61b460b4a9749174b6717251b741754164b061b074bab6a797b491a4a974a674b671a051b74164b0612074ba605250b140b1b7a1b671b74174bab07365326571b741703174ba71bab754705175ba74ba71baa5b4a1b4b65254b1b051b731))).map Grid.toRows)
private def box19941_20_gram256_run0 : Option (Grid 12) := box19941_20_gram256_run0Rows.map Grid.ofRows
private theorem box19941_20_gram256_run0_eq : (box19941_20_gram254_right.bind (run row19941Orientation.signs 32 0xa096a076a67575b4a0949074a96490626532a6b174b164b1a97192719761904163b06370612074ba61b460b4a9749174b6717251b741754164b061b074bab6a797b491a4a974a674b671a051b74164b0612074ba605250b140b1b7a1b671b74174bab07365326571b741703174ba71bab754705175ba74ba71baa5b4a1b4b65254b1b051b731)) = box19941_20_gram256_run0 := by decide +kernel

private def box19941_20_gram256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram256_run0.bind (run row19941Orientation.signs 32 0xa096a076a67575b4a0949074a96490626532a6b174b164b1a97192719761904163b06370612074ba61b460b4a9749174b6717251b741754164b061b074bab6a797b491a4a974))).map Grid.toRows)
private def box19941_20_gram256_run32 : Option (Grid 12) := box19941_20_gram256_run32Rows.map Grid.ofRows
private theorem box19941_20_gram256_run32_eq : (box19941_20_gram256_run0.bind (run row19941Orientation.signs 32 0xa096a076a67575b4a0949074a96490626532a6b174b164b1a97192719761904163b06370612074ba61b460b4a9749174b6717251b741754164b061b074bab6a797b491a4a974)) = box19941_20_gram256_run32 := by decide +kernel

private def box19941_20_gram256_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram256_run32.bind (run row19941Orientation.signs 3 0xa096a076a675))).map Grid.toRows)
private def box19941_20_gram256_run64 : Option (Grid 12) := box19941_20_gram256_run64Rows.map Grid.ofRows
private theorem box19941_20_gram256_run64_eq : (box19941_20_gram256_run32.bind (run row19941Orientation.signs 3 0xa096a076a675)) = box19941_20_gram256_run64 := by decide +kernel

private theorem box19941_20_gram256_run : box19941_20_gram254_right.bind (run row19941Orientation.signs 67 0xa096a076a67575b4a0949074a96490626532a6b174b164b1a97192719761904163b06370612074ba61b460b4a9749174b6717251b741754164b061b074bab6a797b491a4a974a674b671a051b74164b0612074ba605250b140b1b7a1b671b74174bab07365326571b741703174ba71bab754705175ba74ba71baa5b4a1b4b65254b1b051b731) = box19941_20_gram256_run64 :=
  run_from_eq row19941Orientation.signs 32 35 0xa096a076a67575b4a0949074a96490626532a6b174b164b1a97192719761904163b06370612074ba61b460b4a9749174b6717251b741754164b061b074bab6a797b491a4a974a674b671a051b74164b0612074ba605250b140b1b7a1b671b74174bab07365326571b741703174ba71bab754705175ba74ba71baa5b4a1b4b65254b1b051b731 box19941_20_gram256_run0_eq (run_from_eq row19941Orientation.signs 32 3 0xa096a076a67575b4a0949074a96490626532a6b174b164b1a97192719761904163b06370612074ba61b460b4a9749174b6717251b741754164b061b074bab6a797b491a4a974 box19941_20_gram256_run32_eq (box19941_20_gram256_run64_eq))

def box19941_20_gram256 : Tree 12 := .close 67 0xa096a076a67575b4a0949074a96490626532a6b174b164b1a97192719761904163b06370612074ba61b460b4a9749174b6717251b741754164b061b074bab6a797b491a4a974a674b671a051b74164b0612074ba605250b140b1b7a1b671b74174bab07365326571b741703174ba71bab754705175ba74ba71baa5b4a1b4b65254b1b051b731
private theorem box19941_20_gram256_checked : box19941_20_gram256.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram254_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram256_run (by decide +kernel)

def box19941_20_gram254 : Tree 12 := .split 3 0x75baa5b454b1 1 11 (81674856769580) box19941_20_gram255 box19941_20_gram256
private theorem box19941_20_gram254_checked : box19941_20_gram254.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram253_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram254_run box19941_20_gram254_left_eq box19941_20_gram254_right_eq box19941_20_gram255_checked box19941_20_gram256_checked

private def box19941_20_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram253_right.bind (run row19941Orientation.signs 10 0xb1a7b7a474b1b7a1b74174ba71bab74174baa1b4))).map Grid.toRows)
private def box19941_20_gram257_run0 : Option (Grid 12) := box19941_20_gram257_run0Rows.map Grid.ofRows
private theorem box19941_20_gram257_run0_eq : (box19941_20_gram253_right.bind (run row19941Orientation.signs 10 0xb1a7b7a474b1b7a1b74174ba71bab74174baa1b4)) = box19941_20_gram257_run0 := by decide +kernel

private theorem box19941_20_gram257_run : box19941_20_gram253_right.bind (run row19941Orientation.signs 10 0xb1a7b7a474b1b7a1b74174ba71bab74174baa1b4) = box19941_20_gram257_run0 :=
  box19941_20_gram257_run0_eq

def box19941_20_gram257 : Tree 12 := .close 10 0xb1a7b7a474b1b7a1b74174ba71bab74174baa1b4
private theorem box19941_20_gram257_checked : box19941_20_gram257.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram253_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram257_run (by decide +kernel)

def box19941_20_gram253 : Tree 12 := .split 2 0x74bab731 4 11 (93128684350646) box19941_20_gram254 box19941_20_gram257
private theorem box19941_20_gram253_checked : box19941_20_gram253.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram252_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram253_run box19941_20_gram253_left_eq box19941_20_gram253_right_eq box19941_20_gram254_checked box19941_20_gram257_checked

private def box19941_20_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram252_right.bind (run row19941Orientation.signs 5 0x312021b3b253215353b1))).map Grid.toRows)
private def box19941_20_gram258_run0 : Option (Grid 12) := box19941_20_gram258_run0Rows.map Grid.ofRows
private theorem box19941_20_gram258_run0_eq : (box19941_20_gram252_right.bind (run row19941Orientation.signs 5 0x312021b3b253215353b1)) = box19941_20_gram258_run0 := by decide +kernel

private theorem box19941_20_gram258_run : box19941_20_gram252_right.bind (run row19941Orientation.signs 5 0x312021b3b253215353b1) = box19941_20_gram258_run0 :=
  box19941_20_gram258_run0_eq

def box19941_20_gram258 : Tree 12 := .close 5 0x312021b3b253215353b1
private theorem box19941_20_gram258_checked : box19941_20_gram258.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram252_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram258_run (by decide +kernel)

def box19941_20_gram252 : Tree 12 := .split 1 0xb251 3 11 (-93128684350647) box19941_20_gram253 box19941_20_gram258
private theorem box19941_20_gram252_checked : box19941_20_gram252.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram251_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram252_run box19941_20_gram252_left_eq box19941_20_gram252_right_eq box19941_20_gram253_checked box19941_20_gram258_checked

private def box19941_20_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram251_right.bind (run row19941Orientation.signs 7 0xa354a5b14351a1b454b1b251b051))).map Grid.toRows)
private def box19941_20_gram259_run0 : Option (Grid 12) := box19941_20_gram259_run0Rows.map Grid.ofRows
private theorem box19941_20_gram259_run0_eq : (box19941_20_gram251_right.bind (run row19941Orientation.signs 7 0xa354a5b14351a1b454b1b251b051)) = box19941_20_gram259_run0 := by decide +kernel

private theorem box19941_20_gram259_run : box19941_20_gram251_right.bind (run row19941Orientation.signs 7 0xa354a5b14351a1b454b1b251b051) = box19941_20_gram259_run0 :=
  box19941_20_gram259_run0_eq

private def box19941_20_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram259_run0 0 0 3 11 (-93128684350647) false).map Grid.toRows)
private def box19941_20_gram259_left : Option (Grid 12) := box19941_20_gram259_leftRows.map Grid.ofRows
private theorem box19941_20_gram259_left_eq : splitChild? row19941Orientation.signs box19941_20_gram259_run0 0 0 3 11 (-93128684350647) false = box19941_20_gram259_left := by decide +kernel

private def box19941_20_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram259_run0 0 0 3 11 (-93128684350647) true).map Grid.toRows)
private def box19941_20_gram259_right : Option (Grid 12) := box19941_20_gram259_rightRows.map Grid.ofRows
private theorem box19941_20_gram259_right_eq : splitChild? row19941Orientation.signs box19941_20_gram259_run0 0 0 3 11 (-93128684350647) true = box19941_20_gram259_right := by decide +kernel

private def box19941_20_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram259_left.bind (run row19941Orientation.signs 5 0xb073708174ba81b3b731))).map Grid.toRows)
private def box19941_20_gram260_run0 : Option (Grid 12) := box19941_20_gram260_run0Rows.map Grid.ofRows
private theorem box19941_20_gram260_run0_eq : (box19941_20_gram259_left.bind (run row19941Orientation.signs 5 0xb073708174ba81b3b731)) = box19941_20_gram260_run0 := by decide +kernel

private theorem box19941_20_gram260_run : box19941_20_gram259_left.bind (run row19941Orientation.signs 5 0xb073708174ba81b3b731) = box19941_20_gram260_run0 :=
  box19941_20_gram260_run0_eq

private def box19941_20_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram260_run0 0 0 4 11 (93128684350646) false).map Grid.toRows)
private def box19941_20_gram260_left : Option (Grid 12) := box19941_20_gram260_leftRows.map Grid.ofRows
private theorem box19941_20_gram260_left_eq : splitChild? row19941Orientation.signs box19941_20_gram260_run0 0 0 4 11 (93128684350646) false = box19941_20_gram260_left := by decide +kernel

private def box19941_20_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram260_run0 0 0 4 11 (93128684350646) true).map Grid.toRows)
private def box19941_20_gram260_right : Option (Grid 12) := box19941_20_gram260_rightRows.map Grid.ofRows
private theorem box19941_20_gram260_right_eq : splitChild? row19941Orientation.signs box19941_20_gram260_run0 0 0 4 11 (93128684350646) true = box19941_20_gram260_right := by decide +kernel

private def box19941_20_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram260_left.bind (run row19941Orientation.signs 4 0xb07375b470b454b1))).map Grid.toRows)
private def box19941_20_gram261_run0 : Option (Grid 12) := box19941_20_gram261_run0Rows.map Grid.ofRows
private theorem box19941_20_gram261_run0_eq : (box19941_20_gram260_left.bind (run row19941Orientation.signs 4 0xb07375b470b454b1)) = box19941_20_gram261_run0 := by decide +kernel

private theorem box19941_20_gram261_run : box19941_20_gram260_left.bind (run row19941Orientation.signs 4 0xb07375b470b454b1) = box19941_20_gram261_run0 :=
  box19941_20_gram261_run0_eq

private def box19941_20_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram261_run0 0 0 1 11 (104582511931712) false).map Grid.toRows)
private def box19941_20_gram261_left : Option (Grid 12) := box19941_20_gram261_leftRows.map Grid.ofRows
private theorem box19941_20_gram261_left_eq : splitChild? row19941Orientation.signs box19941_20_gram261_run0 0 0 1 11 (104582511931712) false = box19941_20_gram261_left := by decide +kernel

private def box19941_20_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram261_run0 0 0 1 11 (104582511931712) true).map Grid.toRows)
private def box19941_20_gram261_right : Option (Grid 12) := box19941_20_gram261_rightRows.map Grid.ofRows
private theorem box19941_20_gram261_right_eq : splitChild? row19941Orientation.signs box19941_20_gram261_run0 0 0 1 11 (104582511931712) true = box19941_20_gram261_right := by decide +kernel

private def box19941_20_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram261_left.bind (run row19941Orientation.signs 32 0x964264b142b1b291b9619261b251b980213061203210b6a764974296219661b4609491749074807390626152653264b192b1b69190819761b741b98074bab6a7637575b461b4b674a674917487b360b38073b25390626152653264b192b190b1b6719761b7419041612074ba6375b26575b461b4b974917487b360b3653264b1b671b741612074bab6a7637597b475b461b460b491a4a974a674653264b1b671b74174bab6a7637575b4a6746152653264b1b671b74174bab74174bab7416320612074bab6a7a653615360526532a5b1b7417031632074ba71baa1b4b754a354605254b150b140b1b051))).map Grid.toRows)
private def box19941_20_gram262_run0 : Option (Grid 12) := box19941_20_gram262_run0Rows.map Grid.ofRows
private theorem box19941_20_gram262_run0_eq : (box19941_20_gram261_left.bind (run row19941Orientation.signs 32 0x964264b142b1b291b9619261b251b980213061203210b6a764974296219661b4609491749074807390626152653264b192b1b69190819761b741b98074bab6a7637575b461b4b674a674917487b360b38073b25390626152653264b192b190b1b6719761b7419041612074ba6375b26575b461b4b974917487b360b3653264b1b671b741612074bab6a7637597b475b461b460b491a4a974a674653264b1b671b74174bab6a7637575b4a6746152653264b1b671b74174bab74174bab7416320612074bab6a7a653615360526532a5b1b7417031632074ba71baa1b4b754a354605254b150b140b1b051)) = box19941_20_gram262_run0 := by decide +kernel

private def box19941_20_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram262_run0.bind (run row19941Orientation.signs 32 0x964264b142b1b291b9619261b251b980213061203210b6a764974296219661b4609491749074807390626152653264b192b1b69190819761b741b98074bab6a7637575b461b4b674a674917487b360b38073b25390626152653264b192b190b1b6719761b7419041612074ba6375b26575b461b4b974917487b360b3653264b1b671b741612074bab6a7637597b475b461b460b491a4a974a674653264b1b671b74174bab6a7637575b4))).map Grid.toRows)
private def box19941_20_gram262_run32 : Option (Grid 12) := box19941_20_gram262_run32Rows.map Grid.ofRows
private theorem box19941_20_gram262_run32_eq : (box19941_20_gram262_run0.bind (run row19941Orientation.signs 32 0x964264b142b1b291b9619261b251b980213061203210b6a764974296219661b4609491749074807390626152653264b192b1b69190819761b741b98074bab6a7637575b461b4b674a674917487b360b38073b25390626152653264b192b190b1b6719761b7419041612074ba6375b26575b461b4b974917487b360b3653264b1b671b741612074bab6a7637597b475b461b460b491a4a974a674653264b1b671b74174bab6a7637575b4)) = box19941_20_gram262_run32 := by decide +kernel

private def box19941_20_gram262_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram262_run32.bind (run row19941Orientation.signs 32 0x964264b142b1b291b9619261b251b980213061203210b6a764974296219661b4609491749074807390626152653264b192b1b69190819761b741b98074bab6a7637575b461b4b674a674917487b360b38073b25390626152653264b192b190b1b6719761b74190416120))).map Grid.toRows)
private def box19941_20_gram262_run64 : Option (Grid 12) := box19941_20_gram262_run64Rows.map Grid.ofRows
private theorem box19941_20_gram262_run64_eq : (box19941_20_gram262_run32.bind (run row19941Orientation.signs 32 0x964264b142b1b291b9619261b251b980213061203210b6a764974296219661b4609491749074807390626152653264b192b1b69190819761b741b98074bab6a7637575b461b4b674a674917487b360b38073b25390626152653264b192b190b1b6719761b74190416120)) = box19941_20_gram262_run64 := by decide +kernel

private def box19941_20_gram262_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram262_run64.bind (run row19941Orientation.signs 21 0x964264b142b1b291b9619261b251b980213061203210b6a764974296219661b460949174907480739062))).map Grid.toRows)
private def box19941_20_gram262_run96 : Option (Grid 12) := box19941_20_gram262_run96Rows.map Grid.ofRows
private theorem box19941_20_gram262_run96_eq : (box19941_20_gram262_run64.bind (run row19941Orientation.signs 21 0x964264b142b1b291b9619261b251b980213061203210b6a764974296219661b460949174907480739062)) = box19941_20_gram262_run96 := by decide +kernel

private theorem box19941_20_gram262_run : box19941_20_gram261_left.bind (run row19941Orientation.signs 117 0x964264b142b1b291b9619261b251b980213061203210b6a764974296219661b4609491749074807390626152653264b192b1b69190819761b741b98074bab6a7637575b461b4b674a674917487b360b38073b25390626152653264b192b190b1b6719761b7419041612074ba6375b26575b461b4b974917487b360b3653264b1b671b741612074bab6a7637597b475b461b460b491a4a974a674653264b1b671b74174bab6a7637575b4a6746152653264b1b671b74174bab74174bab7416320612074bab6a7a653615360526532a5b1b7417031632074ba71baa1b4b754a354605254b150b140b1b051) = box19941_20_gram262_run96 :=
  run_from_eq row19941Orientation.signs 32 85 0x964264b142b1b291b9619261b251b980213061203210b6a764974296219661b4609491749074807390626152653264b192b1b69190819761b741b98074bab6a7637575b461b4b674a674917487b360b38073b25390626152653264b192b190b1b6719761b7419041612074ba6375b26575b461b4b974917487b360b3653264b1b671b741612074bab6a7637597b475b461b460b491a4a974a674653264b1b671b74174bab6a7637575b4a6746152653264b1b671b74174bab74174bab7416320612074bab6a7a653615360526532a5b1b7417031632074ba71baa1b4b754a354605254b150b140b1b051 box19941_20_gram262_run0_eq (run_from_eq row19941Orientation.signs 32 53 0x964264b142b1b291b9619261b251b980213061203210b6a764974296219661b4609491749074807390626152653264b192b1b69190819761b741b98074bab6a7637575b461b4b674a674917487b360b38073b25390626152653264b192b190b1b6719761b7419041612074ba6375b26575b461b4b974917487b360b3653264b1b671b741612074bab6a7637597b475b461b460b491a4a974a674653264b1b671b74174bab6a7637575b4 box19941_20_gram262_run32_eq (run_from_eq row19941Orientation.signs 32 21 0x964264b142b1b291b9619261b251b980213061203210b6a764974296219661b4609491749074807390626152653264b192b1b69190819761b741b98074bab6a7637575b461b4b674a674917487b360b38073b25390626152653264b192b190b1b6719761b74190416120 box19941_20_gram262_run64_eq (box19941_20_gram262_run96_eq)))

def box19941_20_gram262 : Tree 12 := .close 117 0x964264b142b1b291b9619261b251b980213061203210b6a764974296219661b4609491749074807390626152653264b192b1b69190819761b741b98074bab6a7637575b461b4b674a674917487b360b38073b25390626152653264b192b190b1b6719761b7419041612074ba6375b26575b461b4b974917487b360b3653264b1b671b741612074bab6a7637597b475b461b460b491a4a974a674653264b1b671b74174bab6a7637575b4a6746152653264b1b671b74174bab74174bab7416320612074bab6a7a653615360526532a5b1b7417031632074ba71baa1b4b754a354605254b150b140b1b051
private theorem box19941_20_gram262_checked : box19941_20_gram262.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram261_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram262_run (by decide +kernel)

private def box19941_20_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram261_right.bind (run row19941Orientation.signs 32 0xa16561a4a154a6b3a5b3b6a3a563b653a653536261526532b34163b0321043ba21b460b4b254b63242966375653264b142b1b671b34192b0b980618043bab6a7637561b4b0738073a653b25390626052653292b150b186919081b671b341904164b0b98043bab6a79076637561b4917487b381b370b3b0738073a653b253615361526052653250b19781b671b341a3419031403164b06320612043ba93b8b6a786a7937575b491a4b974a9749574a8b387b381b370b3b073a65360526532a5b150b197814351b341632074ba71baa3b775b4a1b495a487b381b3b073605254b143b150b1b671b051b341b731))).map Grid.toRows)
private def box19941_20_gram263_run0 : Option (Grid 12) := box19941_20_gram263_run0Rows.map Grid.ofRows
private theorem box19941_20_gram263_run0_eq : (box19941_20_gram261_right.bind (run row19941Orientation.signs 32 0xa16561a4a154a6b3a5b3b6a3a563b653a653536261526532b34163b0321043ba21b460b4b254b63242966375653264b142b1b671b34192b0b980618043bab6a7637561b4b0738073a653b25390626052653292b150b186919081b671b341904164b0b98043bab6a79076637561b4917487b381b370b3b0738073a653b253615361526052653250b19781b671b341a3419031403164b06320612043ba93b8b6a786a7937575b491a4b974a9749574a8b387b381b370b3b073a65360526532a5b150b197814351b341632074ba71baa3b775b4a1b495a487b381b3b073605254b143b150b1b671b051b341b731)) = box19941_20_gram263_run0 := by decide +kernel

private def box19941_20_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram263_run0.bind (run row19941Orientation.signs 32 0xa16561a4a154a6b3a5b3b6a3a563b653a653536261526532b34163b0321043ba21b460b4b254b63242966375653264b142b1b671b34192b0b980618043bab6a7637561b4b0738073a653b25390626052653292b150b186919081b671b341904164b0b98043bab6a79076637561b4917487b381b370b3b0738073a653b253615361526052653250b19781b671b341a3419031403164b06320612043ba93b8b6a786a7937575b491a4b974a974))).map Grid.toRows)
private def box19941_20_gram263_run32 : Option (Grid 12) := box19941_20_gram263_run32Rows.map Grid.ofRows
private theorem box19941_20_gram263_run32_eq : (box19941_20_gram263_run0.bind (run row19941Orientation.signs 32 0xa16561a4a154a6b3a5b3b6a3a563b653a653536261526532b34163b0321043ba21b460b4b254b63242966375653264b142b1b671b34192b0b980618043bab6a7637561b4b0738073a653b25390626052653292b150b186919081b671b341904164b0b98043bab6a79076637561b4917487b381b370b3b0738073a653b253615361526052653250b19781b671b341a3419031403164b06320612043ba93b8b6a786a7937575b491a4b974a974)) = box19941_20_gram263_run32 := by decide +kernel

private def box19941_20_gram263_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram263_run32.bind (run row19941Orientation.signs 32 0xa16561a4a154a6b3a5b3b6a3a563b653a653536261526532b34163b0321043ba21b460b4b254b63242966375653264b142b1b671b34192b0b980618043bab6a7637561b4b0738073a653b25390626052653292b150b186919081b671b341904164b0b98043bab6a790766375))).map Grid.toRows)
private def box19941_20_gram263_run64 : Option (Grid 12) := box19941_20_gram263_run64Rows.map Grid.ofRows
private theorem box19941_20_gram263_run64_eq : (box19941_20_gram263_run32.bind (run row19941Orientation.signs 32 0xa16561a4a154a6b3a5b3b6a3a563b653a653536261526532b34163b0321043ba21b460b4b254b63242966375653264b142b1b671b34192b0b980618043bab6a7637561b4b0738073a653b25390626052653292b150b186919081b671b341904164b0b98043bab6a790766375)) = box19941_20_gram263_run64 := by decide +kernel

private def box19941_20_gram263_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram263_run64.bind (run row19941Orientation.signs 22 0xa16561a4a154a6b3a5b3b6a3a563b653a653536261526532b34163b0321043ba21b460b4b254b63242966375))).map Grid.toRows)
private def box19941_20_gram263_run96 : Option (Grid 12) := box19941_20_gram263_run96Rows.map Grid.ofRows
private theorem box19941_20_gram263_run96_eq : (box19941_20_gram263_run64.bind (run row19941Orientation.signs 22 0xa16561a4a154a6b3a5b3b6a3a563b653a653536261526532b34163b0321043ba21b460b4b254b63242966375)) = box19941_20_gram263_run96 := by decide +kernel

private theorem box19941_20_gram263_run : box19941_20_gram261_right.bind (run row19941Orientation.signs 118 0xa16561a4a154a6b3a5b3b6a3a563b653a653536261526532b34163b0321043ba21b460b4b254b63242966375653264b142b1b671b34192b0b980618043bab6a7637561b4b0738073a653b25390626052653292b150b186919081b671b341904164b0b98043bab6a79076637561b4917487b381b370b3b0738073a653b253615361526052653250b19781b671b341a3419031403164b06320612043ba93b8b6a786a7937575b491a4b974a9749574a8b387b381b370b3b073a65360526532a5b150b197814351b341632074ba71baa3b775b4a1b495a487b381b3b073605254b143b150b1b671b051b341b731) = box19941_20_gram263_run96 :=
  run_from_eq row19941Orientation.signs 32 86 0xa16561a4a154a6b3a5b3b6a3a563b653a653536261526532b34163b0321043ba21b460b4b254b63242966375653264b142b1b671b34192b0b980618043bab6a7637561b4b0738073a653b25390626052653292b150b186919081b671b341904164b0b98043bab6a79076637561b4917487b381b370b3b0738073a653b253615361526052653250b19781b671b341a3419031403164b06320612043ba93b8b6a786a7937575b491a4b974a9749574a8b387b381b370b3b073a65360526532a5b150b197814351b341632074ba71baa3b775b4a1b495a487b381b3b073605254b143b150b1b671b051b341b731 box19941_20_gram263_run0_eq (run_from_eq row19941Orientation.signs 32 54 0xa16561a4a154a6b3a5b3b6a3a563b653a653536261526532b34163b0321043ba21b460b4b254b63242966375653264b142b1b671b34192b0b980618043bab6a7637561b4b0738073a653b25390626052653292b150b186919081b671b341904164b0b98043bab6a79076637561b4917487b381b370b3b0738073a653b253615361526052653250b19781b671b341a3419031403164b06320612043ba93b8b6a786a7937575b491a4b974a974 box19941_20_gram263_run32_eq (run_from_eq row19941Orientation.signs 32 22 0xa16561a4a154a6b3a5b3b6a3a563b653a653536261526532b34163b0321043ba21b460b4b254b63242966375653264b142b1b671b34192b0b980618043bab6a7637561b4b0738073a653b25390626052653292b150b186919081b671b341904164b0b98043bab6a790766375 box19941_20_gram263_run64_eq (box19941_20_gram263_run96_eq)))

def box19941_20_gram263 : Tree 12 := .close 118 0xa16561a4a154a6b3a5b3b6a3a563b653a653536261526532b34163b0321043ba21b460b4b254b63242966375653264b142b1b671b34192b0b980618043bab6a7637561b4b0738073a653b25390626052653292b150b186919081b671b341904164b0b98043bab6a79076637561b4917487b381b370b3b0738073a653b253615361526052653250b19781b671b341a3419031403164b06320612043ba93b8b6a786a7937575b491a4b974a9749574a8b387b381b370b3b073a65360526532a5b150b197814351b341632074ba71baa3b775b4a1b495a487b381b3b073605254b143b150b1b671b051b341b731
private theorem box19941_20_gram263_checked : box19941_20_gram263.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram261_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram263_run (by decide +kernel)

def box19941_20_gram261 : Tree 12 := .split 4 0xb07375b470b454b1 1 11 (104582511931712) box19941_20_gram262 box19941_20_gram263
private theorem box19941_20_gram261_checked : box19941_20_gram261.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram260_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram261_run box19941_20_gram261_left_eq box19941_20_gram261_right_eq box19941_20_gram262_checked box19941_20_gram263_checked

private def box19941_20_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram260_right.bind (run row19941Orientation.signs 32 0x861061a761b48194a6749174807364b1b6918691976184b0612074ba61b960b9b6a786a764a761b4b974a6749174907487b38073906264b192b19081b671b741904174bab6a797b4b974a674917487b3605250b1b74174ba97b491a4a974b073b741703174ba71baa1b470b4b741))).map Grid.toRows)
private def box19941_20_gram264_run0 : Option (Grid 12) := box19941_20_gram264_run0Rows.map Grid.ofRows
private theorem box19941_20_gram264_run0_eq : (box19941_20_gram260_right.bind (run row19941Orientation.signs 32 0x861061a761b48194a6749174807364b1b6918691976184b0612074ba61b960b9b6a786a764a761b4b974a6749174907487b38073906264b192b19081b671b741904174bab6a797b4b974a674917487b3605250b1b74174ba97b491a4a974b073b741703174ba71baa1b470b4b741)) = box19941_20_gram264_run0 := by decide +kernel

private def box19941_20_gram264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram264_run0.bind (run row19941Orientation.signs 23 0x861061a761b48194a6749174807364b1b6918691976184b0612074ba61b960b9b6a786a764a761b4b974a6749174))).map Grid.toRows)
private def box19941_20_gram264_run32 : Option (Grid 12) := box19941_20_gram264_run32Rows.map Grid.ofRows
private theorem box19941_20_gram264_run32_eq : (box19941_20_gram264_run0.bind (run row19941Orientation.signs 23 0x861061a761b48194a6749174807364b1b6918691976184b0612074ba61b960b9b6a786a764a761b4b974a6749174)) = box19941_20_gram264_run32 := by decide +kernel

private theorem box19941_20_gram264_run : box19941_20_gram260_right.bind (run row19941Orientation.signs 55 0x861061a761b48194a6749174807364b1b6918691976184b0612074ba61b960b9b6a786a764a761b4b974a6749174907487b38073906264b192b19081b671b741904174bab6a797b4b974a674917487b3605250b1b74174ba97b491a4a974b073b741703174ba71baa1b470b4b741) = box19941_20_gram264_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0x861061a761b48194a6749174807364b1b6918691976184b0612074ba61b960b9b6a786a764a761b4b974a6749174907487b38073906264b192b19081b671b741904174bab6a797b4b974a674917487b3605250b1b74174ba97b491a4a974b073b741703174ba71baa1b470b4b741 box19941_20_gram264_run0_eq (box19941_20_gram264_run32_eq)

def box19941_20_gram264 : Tree 12 := .close 55 0x861061a761b48194a6749174807364b1b6918691976184b0612074ba61b960b9b6a786a764a761b4b974a6749174907487b38073906264b192b19081b671b741904174bab6a797b4b974a674917487b3605250b1b74174ba97b491a4a974b073b741703174ba71baa1b470b4b741
private theorem box19941_20_gram264_checked : box19941_20_gram264.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram260_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram264_run (by decide +kernel)

def box19941_20_gram260 : Tree 12 := .split 5 0xb073708174ba81b3b731 4 11 (93128684350646) box19941_20_gram261 box19941_20_gram264
private theorem box19941_20_gram260_checked : box19941_20_gram260.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram259_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram260_run box19941_20_gram260_left_eq box19941_20_gram260_right_eq box19941_20_gram261_checked box19941_20_gram264_checked

private def box19941_20_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram259_right.bind (run row19941Orientation.signs 32 0xa372a362a6326351723161203210a276a2b372b3a653b2537253215353626052653260327531a3215021213063203210a27621b5a2b3b253725353626052753150212130321021b5b25353626532213063203210a2b521b5b253))).map Grid.toRows)
private def box19941_20_gram265_run0 : Option (Grid 12) := box19941_20_gram265_run0Rows.map Grid.ofRows
private theorem box19941_20_gram265_run0_eq : (box19941_20_gram259_right.bind (run row19941Orientation.signs 32 0xa372a362a6326351723161203210a276a2b372b3a653b2537253215353626052653260327531a3215021213063203210a27621b5a2b3b253725353626052753150212130321021b5b25353626532213063203210a2b521b5b253)) = box19941_20_gram265_run0 := by decide +kernel

private def box19941_20_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram265_run0.bind (run row19941Orientation.signs 13 0xa372a362a6326351723161203210a276a2b372b3a653b2537253))).map Grid.toRows)
private def box19941_20_gram265_run32 : Option (Grid 12) := box19941_20_gram265_run32Rows.map Grid.ofRows
private theorem box19941_20_gram265_run32_eq : (box19941_20_gram265_run0.bind (run row19941Orientation.signs 13 0xa372a362a6326351723161203210a276a2b372b3a653b2537253)) = box19941_20_gram265_run32 := by decide +kernel

private theorem box19941_20_gram265_run : box19941_20_gram259_right.bind (run row19941Orientation.signs 45 0xa372a362a6326351723161203210a276a2b372b3a653b2537253215353626052653260327531a3215021213063203210a27621b5a2b3b253725353626052753150212130321021b5b25353626532213063203210a2b521b5b253) = box19941_20_gram265_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0xa372a362a6326351723161203210a276a2b372b3a653b2537253215353626052653260327531a3215021213063203210a27621b5a2b3b253725353626052753150212130321021b5b25353626532213063203210a2b521b5b253 box19941_20_gram265_run0_eq (box19941_20_gram265_run32_eq)

def box19941_20_gram265 : Tree 12 := .close 45 0xa372a362a6326351723161203210a276a2b372b3a653b2537253215353626052653260327531a3215021213063203210a27621b5a2b3b253725353626052753150212130321021b5b25353626532213063203210a2b521b5b253
private theorem box19941_20_gram265_checked : box19941_20_gram265.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram259_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram265_run (by decide +kernel)

def box19941_20_gram259 : Tree 12 := .split 7 0xa354a5b14351a1b454b1b251b051 3 11 (-93128684350647) box19941_20_gram260 box19941_20_gram265
private theorem box19941_20_gram259_checked : box19941_20_gram259.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram251_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram259_run box19941_20_gram259_left_eq box19941_20_gram259_right_eq box19941_20_gram260_checked box19941_20_gram265_checked

def box19941_20_gram251 : Tree 12 := .split 0 0x0 1 11 (93128684350646) box19941_20_gram252 box19941_20_gram259
theorem box19941_20_gram251_checked : box19941_20_gram251.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram215_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram251_run box19941_20_gram251_left_eq box19941_20_gram251_right_eq box19941_20_gram252_checked box19941_20_gram259_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
