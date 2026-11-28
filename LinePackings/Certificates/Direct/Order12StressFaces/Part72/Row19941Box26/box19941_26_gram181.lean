module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

/-! # Gram checks for row 19941 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_26_gram181_run : box19941_26_gram153_right.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram153_right :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram153_right

private def box19941_26_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram153_right 0 0 3 11 (-147469345856712) false).map Grid.toRows)
private def box19941_26_gram181_left : Option (Grid 12) := box19941_26_gram181_leftRows.map Grid.ofRows
private theorem box19941_26_gram181_left_eq : splitChild? row19941Orientation.signs box19941_26_gram153_right 0 0 3 11 (-147469345856712) false = box19941_26_gram181_left := by decide +kernel

private def box19941_26_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram153_right 0 0 3 11 (-147469345856712) true).map Grid.toRows)
private def box19941_26_gram181_right : Option (Grid 12) := box19941_26_gram181_rightRows.map Grid.ofRows
private theorem box19941_26_gram181_right_eq : splitChild? row19941Orientation.signs box19941_26_gram153_right 0 0 3 11 (-147469345856712) true = box19941_26_gram181_right := by decide +kernel

private def box19941_26_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram181_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_26_gram182_run0 : Option (Grid 12) := box19941_26_gram182_run0Rows.map Grid.ofRows
private theorem box19941_26_gram182_run0_eq : (box19941_26_gram181_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_26_gram182_run0 := by decide +kernel

private theorem box19941_26_gram182_run : box19941_26_gram181_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_26_gram182_run0 :=
  box19941_26_gram182_run0_eq

def box19941_26_gram182 : Tree 12 := .close 1 0xb031
private theorem box19941_26_gram182_checked : box19941_26_gram182.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram181_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram182_run (by decide +kernel)

private theorem box19941_26_gram183_run : box19941_26_gram181_right.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram181_right :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram181_right

private def box19941_26_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram181_right 0 0 1 11 (95592158019744) false).map Grid.toRows)
private def box19941_26_gram183_left : Option (Grid 12) := box19941_26_gram183_leftRows.map Grid.ofRows
private theorem box19941_26_gram183_left_eq : splitChild? row19941Orientation.signs box19941_26_gram181_right 0 0 1 11 (95592158019744) false = box19941_26_gram183_left := by decide +kernel

private def box19941_26_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram181_right 0 0 1 11 (95592158019744) true).map Grid.toRows)
private def box19941_26_gram183_right : Option (Grid 12) := box19941_26_gram183_rightRows.map Grid.ofRows
private theorem box19941_26_gram183_right_eq : splitChild? row19941Orientation.signs box19941_26_gram181_right 0 0 1 11 (95592158019744) true = box19941_26_gram183_right := by decide +kernel

private def box19941_26_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram183_left.bind (run row19941Orientation.signs 3 0x74bab731b031))).map Grid.toRows)
private def box19941_26_gram184_run0 : Option (Grid 12) := box19941_26_gram184_run0Rows.map Grid.ofRows
private theorem box19941_26_gram184_run0_eq : (box19941_26_gram183_left.bind (run row19941Orientation.signs 3 0x74bab731b031)) = box19941_26_gram184_run0 := by decide +kernel

private theorem box19941_26_gram184_run : box19941_26_gram183_left.bind (run row19941Orientation.signs 3 0x74bab731b031) = box19941_26_gram184_run0 :=
  box19941_26_gram184_run0_eq

private def box19941_26_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram184_run0 0 0 4 11 (95592158019744) false).map Grid.toRows)
private def box19941_26_gram184_left : Option (Grid 12) := box19941_26_gram184_leftRows.map Grid.ofRows
private theorem box19941_26_gram184_left_eq : splitChild? row19941Orientation.signs box19941_26_gram184_run0 0 0 4 11 (95592158019744) false = box19941_26_gram184_left := by decide +kernel

private def box19941_26_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram184_run0 0 0 4 11 (95592158019744) true).map Grid.toRows)
private def box19941_26_gram184_right : Option (Grid 12) := box19941_26_gram184_rightRows.map Grid.ofRows
private theorem box19941_26_gram184_right_eq : splitChild? row19941Orientation.signs box19941_26_gram184_run0 0 0 4 11 (95592158019744) true = box19941_26_gram184_right := by decide +kernel

private def box19941_26_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram184_left.bind (run row19941Orientation.signs 23 0x97b490b1b741904174ba917497b491a4b974a974b74174bab74174bab073b741703174ba71baa9b4a1b470b4b741))).map Grid.toRows)
private def box19941_26_gram185_run0 : Option (Grid 12) := box19941_26_gram185_run0Rows.map Grid.ofRows
private theorem box19941_26_gram185_run0_eq : (box19941_26_gram184_left.bind (run row19941Orientation.signs 23 0x97b490b1b741904174ba917497b491a4b974a974b74174bab74174bab073b741703174ba71baa9b4a1b470b4b741)) = box19941_26_gram185_run0 := by decide +kernel

private theorem box19941_26_gram185_run : box19941_26_gram184_left.bind (run row19941Orientation.signs 23 0x97b490b1b741904174ba917497b491a4b974a974b74174bab74174bab073b741703174ba71baa9b4a1b470b4b741) = box19941_26_gram185_run0 :=
  box19941_26_gram185_run0_eq

private def box19941_26_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram185_run0 0 0 3 11 (-132849062924465) false).map Grid.toRows)
private def box19941_26_gram185_left : Option (Grid 12) := box19941_26_gram185_leftRows.map Grid.ofRows
private theorem box19941_26_gram185_left_eq : splitChild? row19941Orientation.signs box19941_26_gram185_run0 0 0 3 11 (-132849062924465) false = box19941_26_gram185_left := by decide +kernel

private def box19941_26_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram185_run0 0 0 3 11 (-132849062924465) true).map Grid.toRows)
private def box19941_26_gram185_right : Option (Grid 12) := box19941_26_gram185_rightRows.map Grid.ofRows
private theorem box19941_26_gram185_right_eq : splitChild? row19941Orientation.signs box19941_26_gram185_run0 0 0 3 11 (-132849062924465) true = box19941_26_gram185_right := by decide +kernel

private def box19941_26_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram185_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_26_gram186_run0 : Option (Grid 12) := box19941_26_gram186_run0Rows.map Grid.ofRows
private theorem box19941_26_gram186_run0_eq : (box19941_26_gram185_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_26_gram186_run0 := by decide +kernel

private theorem box19941_26_gram186_run : box19941_26_gram185_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_26_gram186_run0 :=
  box19941_26_gram186_run0_eq

def box19941_26_gram186 : Tree 12 := .close 1 0xb031
private theorem box19941_26_gram186_checked : box19941_26_gram186.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram185_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram186_run (by decide +kernel)

private def box19941_26_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram185_right.bind (run row19941Orientation.signs 32 0x74ba61b4b97491746152653264b1b6719761b74174ba63b8b6a7b265a6749174b6719761b74174ba61b491746152653264b1b671b74174ba63b8b6a761b4a67464b1b671b74174ba61b46152653264b19081b74174ba63b8b6a7a6748173b671b74174ba87b381b3b073))).map Grid.toRows)
private def box19941_26_gram187_run0 : Option (Grid 12) := box19941_26_gram187_run0Rows.map Grid.ofRows
private theorem box19941_26_gram187_run0_eq : (box19941_26_gram185_right.bind (run row19941Orientation.signs 32 0x74ba61b4b97491746152653264b1b6719761b74174ba63b8b6a7b265a6749174b6719761b74174ba61b491746152653264b1b671b74174ba63b8b6a761b4a67464b1b671b74174ba61b46152653264b19081b74174ba63b8b6a7a6748173b671b74174ba87b381b3b073)) = box19941_26_gram187_run0 := by decide +kernel

private def box19941_26_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram187_run0.bind (run row19941Orientation.signs 21 0x74ba61b4b97491746152653264b1b6719761b74174ba63b8b6a7b265a6749174b6719761b74174ba61b4))).map Grid.toRows)
private def box19941_26_gram187_run32 : Option (Grid 12) := box19941_26_gram187_run32Rows.map Grid.ofRows
private theorem box19941_26_gram187_run32_eq : (box19941_26_gram187_run0.bind (run row19941Orientation.signs 21 0x74ba61b4b97491746152653264b1b6719761b74174ba63b8b6a7b265a6749174b6719761b74174ba61b4)) = box19941_26_gram187_run32 := by decide +kernel

private theorem box19941_26_gram187_run : box19941_26_gram185_right.bind (run row19941Orientation.signs 53 0x74ba61b4b97491746152653264b1b6719761b74174ba63b8b6a7b265a6749174b6719761b74174ba61b491746152653264b1b671b74174ba63b8b6a761b4a67464b1b671b74174ba61b46152653264b19081b74174ba63b8b6a7a6748173b671b74174ba87b381b3b073) = box19941_26_gram187_run32 :=
  run_from_eq row19941Orientation.signs 32 21 0x74ba61b4b97491746152653264b1b6719761b74174ba63b8b6a7b265a6749174b6719761b74174ba61b491746152653264b1b671b74174ba63b8b6a761b4a67464b1b671b74174ba61b46152653264b19081b74174ba63b8b6a7a6748173b671b74174ba87b381b3b073 box19941_26_gram187_run0_eq (box19941_26_gram187_run32_eq)

private def box19941_26_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram187_run32 0 0 1 11 (84273847033508) false).map Grid.toRows)
private def box19941_26_gram187_left : Option (Grid 12) := box19941_26_gram187_leftRows.map Grid.ofRows
private theorem box19941_26_gram187_left_eq : splitChild? row19941Orientation.signs box19941_26_gram187_run32 0 0 1 11 (84273847033508) false = box19941_26_gram187_left := by decide +kernel

private def box19941_26_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram187_run32 0 0 1 11 (84273847033508) true).map Grid.toRows)
private def box19941_26_gram187_right : Option (Grid 12) := box19941_26_gram187_rightRows.map Grid.ofRows
private theorem box19941_26_gram187_right_eq : splitChild? row19941Orientation.signs box19941_26_gram187_run32 0 0 1 11 (84273847033508) true = box19941_26_gram187_right := by decide +kernel

private def box19941_26_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram187_left.bind (run row19941Orientation.signs 32 0x80a18091a87187418490a190819071909180a9409740a096a07670946094a974a67491749074a8b381738073906274b164b192b1b6719761b7417031612074ba71baa3b7b6a7b265a1b461b46094b9749174907487b39062605274b164b192b160b150b140b1b6719761b251b051b741))).map Grid.toRows)
private def box19941_26_gram188_run0 : Option (Grid 12) := box19941_26_gram188_run0Rows.map Grid.ofRows
private theorem box19941_26_gram188_run0_eq : (box19941_26_gram187_left.bind (run row19941Orientation.signs 32 0x80a18091a87187418490a190819071909180a9409740a096a07670946094a974a67491749074a8b381738073906274b164b192b1b6719761b7417031612074ba71baa3b7b6a7b265a1b461b46094b9749174907487b39062605274b164b192b160b150b140b1b6719761b251b051b741)) = box19941_26_gram188_run0 := by decide +kernel

private def box19941_26_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram188_run0.bind (run row19941Orientation.signs 24 0x80a18091a87187418490a190819071909180a9409740a096a07670946094a974a67491749074a8b381738073906274b1))).map Grid.toRows)
private def box19941_26_gram188_run32 : Option (Grid 12) := box19941_26_gram188_run32Rows.map Grid.ofRows
private theorem box19941_26_gram188_run32_eq : (box19941_26_gram188_run0.bind (run row19941Orientation.signs 24 0x80a18091a87187418490a190819071909180a9409740a096a07670946094a974a67491749074a8b381738073906274b1)) = box19941_26_gram188_run32 := by decide +kernel

private theorem box19941_26_gram188_run : box19941_26_gram187_left.bind (run row19941Orientation.signs 56 0x80a18091a87187418490a190819071909180a9409740a096a07670946094a974a67491749074a8b381738073906274b164b192b1b6719761b7417031612074ba71baa3b7b6a7b265a1b461b46094b9749174907487b39062605274b164b192b160b150b140b1b6719761b251b051b741) = box19941_26_gram188_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0x80a18091a87187418490a190819071909180a9409740a096a07670946094a974a67491749074a8b381738073906274b164b192b1b6719761b7417031612074ba71baa3b7b6a7b265a1b461b46094b9749174907487b39062605274b164b192b160b150b140b1b6719761b251b051b741 box19941_26_gram188_run0_eq (box19941_26_gram188_run32_eq)

def box19941_26_gram188 : Tree 12 := .close 56 0x80a18091a87187418490a190819071909180a9409740a096a07670946094a974a67491749074a8b381738073906274b164b192b1b6719761b7417031612074ba71baa3b7b6a7b265a1b461b46094b9749174907487b39062605274b164b192b160b150b140b1b6719761b251b051b741
private theorem box19941_26_gram188_checked : box19941_26_gram188.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram187_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram188_run (by decide +kernel)

private def box19941_26_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram187_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_26_gram189_run0 : Option (Grid 12) := box19941_26_gram189_run0Rows.map Grid.ofRows
private theorem box19941_26_gram189_run0_eq : (box19941_26_gram187_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_26_gram189_run0 := by decide +kernel

private theorem box19941_26_gram189_run : box19941_26_gram187_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_26_gram189_run0 :=
  box19941_26_gram189_run0_eq

def box19941_26_gram189 : Tree 12 := .close 1 0xb031
private theorem box19941_26_gram189_checked : box19941_26_gram189.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram187_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram189_run (by decide +kernel)

def box19941_26_gram187 : Tree 12 := .split 53 0x74ba61b4b97491746152653264b1b6719761b74174ba63b8b6a7b265a6749174b6719761b74174ba61b491746152653264b1b671b74174ba63b8b6a761b4a67464b1b671b74174ba61b46152653264b19081b74174ba63b8b6a7a6748173b671b74174ba87b381b3b073 1 11 (84273847033508) box19941_26_gram188 box19941_26_gram189
private theorem box19941_26_gram187_checked : box19941_26_gram187.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram185_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram187_run box19941_26_gram187_left_eq box19941_26_gram187_right_eq box19941_26_gram188_checked box19941_26_gram189_checked

def box19941_26_gram185 : Tree 12 := .split 23 0x97b490b1b741904174ba917497b491a4b974a974b74174bab74174bab073b741703174ba71baa9b4a1b470b4b741 3 11 (-132849062924465) box19941_26_gram186 box19941_26_gram187
private theorem box19941_26_gram185_checked : box19941_26_gram185.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram184_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram185_run box19941_26_gram185_left_eq box19941_26_gram185_right_eq box19941_26_gram186_checked box19941_26_gram187_checked

private def box19941_26_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram184_right.bind (run row19941Orientation.signs 7 0xba71b74174ba71baa1b4b74174ba))).map Grid.toRows)
private def box19941_26_gram190_run0 : Option (Grid 12) := box19941_26_gram190_run0Rows.map Grid.ofRows
private theorem box19941_26_gram190_run0_eq : (box19941_26_gram184_right.bind (run row19941Orientation.signs 7 0xba71b74174ba71baa1b4b74174ba)) = box19941_26_gram190_run0 := by decide +kernel

private theorem box19941_26_gram190_run : box19941_26_gram184_right.bind (run row19941Orientation.signs 7 0xba71b74174ba71baa1b4b74174ba) = box19941_26_gram190_run0 :=
  box19941_26_gram190_run0_eq

def box19941_26_gram190 : Tree 12 := .close 7 0xba71b74174ba71baa1b4b74174ba
private theorem box19941_26_gram190_checked : box19941_26_gram190.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram184_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram190_run (by decide +kernel)

def box19941_26_gram184 : Tree 12 := .split 3 0x74bab731b031 4 11 (95592158019744) box19941_26_gram185 box19941_26_gram190
private theorem box19941_26_gram184_checked : box19941_26_gram184.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram183_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram184_run box19941_26_gram184_left_eq box19941_26_gram184_right_eq box19941_26_gram185_checked box19941_26_gram190_checked

private def box19941_26_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram183_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_26_gram191_run0 : Option (Grid 12) := box19941_26_gram191_run0Rows.map Grid.ofRows
private theorem box19941_26_gram191_run0_eq : (box19941_26_gram183_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_26_gram191_run0 := by decide +kernel

private theorem box19941_26_gram191_run : box19941_26_gram183_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_26_gram191_run0 :=
  box19941_26_gram191_run0_eq

def box19941_26_gram191 : Tree 12 := .close 1 0xb031
private theorem box19941_26_gram191_checked : box19941_26_gram191.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram183_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram191_run (by decide +kernel)

def box19941_26_gram183 : Tree 12 := .split 0 0x0 1 11 (95592158019744) box19941_26_gram184 box19941_26_gram191
private theorem box19941_26_gram183_checked : box19941_26_gram183.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram181_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram183_run box19941_26_gram183_left_eq box19941_26_gram183_right_eq box19941_26_gram184_checked box19941_26_gram191_checked

def box19941_26_gram181 : Tree 12 := .split 0 0x0 3 11 (-147469345856712) box19941_26_gram182 box19941_26_gram183
theorem box19941_26_gram181_checked : box19941_26_gram181.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram153_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram181_run box19941_26_gram181_left_eq box19941_26_gram181_right_eq box19941_26_gram182_checked box19941_26_gram183_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
