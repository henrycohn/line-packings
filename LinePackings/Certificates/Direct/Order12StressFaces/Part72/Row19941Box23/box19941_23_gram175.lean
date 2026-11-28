module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.Bounds

/-! # Gram checks for row 19941 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_23_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram163_right.bind (run row19941Orientation.signs 4 0x708187b381b3b341))).map Grid.toRows)
private def box19941_23_gram175_run0 : Option (Grid 12) := box19941_23_gram175_run0Rows.map Grid.ofRows
private theorem box19941_23_gram175_run0_eq : (box19941_23_gram163_right.bind (run row19941Orientation.signs 4 0x708187b381b3b341)) = box19941_23_gram175_run0 := by decide +kernel

private theorem box19941_23_gram175_run : box19941_23_gram163_right.bind (run row19941Orientation.signs 4 0x708187b381b3b341) = box19941_23_gram175_run0 :=
  box19941_23_gram175_run0_eq

private def box19941_23_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram175_run0 0 0 4 11 (60200440474820) false).map Grid.toRows)
private def box19941_23_gram175_left : Option (Grid 12) := box19941_23_gram175_leftRows.map Grid.ofRows
private theorem box19941_23_gram175_left_eq : splitChild? row19941Orientation.signs box19941_23_gram175_run0 0 0 4 11 (60200440474820) false = box19941_23_gram175_left := by decide +kernel

private def box19941_23_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram175_run0 0 0 4 11 (60200440474820) true).map Grid.toRows)
private def box19941_23_gram175_right : Option (Grid 12) := box19941_23_gram175_rightRows.map Grid.ofRows
private theorem box19941_23_gram175_right_eq : splitChild? row19941Orientation.signs box19941_23_gram175_run0 0 0 4 11 (60200440474820) true = box19941_23_gram175_right := by decide +kernel

private def box19941_23_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram175_left.bind (run row19941Orientation.signs 3 0x708181b3b341))).map Grid.toRows)
private def box19941_23_gram176_run0 : Option (Grid 12) := box19941_23_gram176_run0Rows.map Grid.ofRows
private theorem box19941_23_gram176_run0_eq : (box19941_23_gram175_left.bind (run row19941Orientation.signs 3 0x708181b3b341)) = box19941_23_gram176_run0 := by decide +kernel

private theorem box19941_23_gram176_run : box19941_23_gram175_left.bind (run row19941Orientation.signs 3 0x708181b3b341) = box19941_23_gram176_run0 :=
  box19941_23_gram176_run0_eq

private def box19941_23_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram176_run0 0 0 1 11 (82972851789725) false).map Grid.toRows)
private def box19941_23_gram176_left : Option (Grid 12) := box19941_23_gram176_leftRows.map Grid.ofRows
private theorem box19941_23_gram176_left_eq : splitChild? row19941Orientation.signs box19941_23_gram176_run0 0 0 1 11 (82972851789725) false = box19941_23_gram176_left := by decide +kernel

private def box19941_23_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram176_run0 0 0 1 11 (82972851789725) true).map Grid.toRows)
private def box19941_23_gram176_right : Option (Grid 12) := box19941_23_gram176_rightRows.map Grid.ofRows
private theorem box19941_23_gram176_right_eq : splitChild? row19941Orientation.signs box19941_23_gram176_run0 0 0 1 11 (82972851789725) true = box19941_23_gram176_right := by decide +kernel

private def box19941_23_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram176_left.bind (run row19941Orientation.signs 31 0x61b460b464b184b081736052653250b140b1b671632087b3b0736153605250b16571b341a341703143ba71baa5b4a1b4b073b65254b143b1b251b051b731))).map Grid.toRows)
private def box19941_23_gram177_run0 : Option (Grid 12) := box19941_23_gram177_run0Rows.map Grid.ofRows
private theorem box19941_23_gram177_run0_eq : (box19941_23_gram176_left.bind (run row19941Orientation.signs 31 0x61b460b464b184b081736052653250b140b1b671632087b3b0736153605250b16571b341a341703143ba71baa5b4a1b4b073b65254b143b1b251b051b731)) = box19941_23_gram177_run0 := by decide +kernel

private theorem box19941_23_gram177_run : box19941_23_gram176_left.bind (run row19941Orientation.signs 31 0x61b460b464b184b081736052653250b140b1b671632087b3b0736153605250b16571b341a341703143ba71baa5b4a1b4b073b65254b143b1b251b051b731) = box19941_23_gram177_run0 :=
  box19941_23_gram177_run0_eq

private def box19941_23_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram177_run0 0 0 3 11 (-125941613703815) false).map Grid.toRows)
private def box19941_23_gram177_left : Option (Grid 12) := box19941_23_gram177_leftRows.map Grid.ofRows
private theorem box19941_23_gram177_left_eq : splitChild? row19941Orientation.signs box19941_23_gram177_run0 0 0 3 11 (-125941613703815) false = box19941_23_gram177_left := by decide +kernel

private def box19941_23_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram177_run0 0 0 3 11 (-125941613703815) true).map Grid.toRows)
private def box19941_23_gram177_right : Option (Grid 12) := box19941_23_gram177_rightRows.map Grid.ofRows
private theorem box19941_23_gram177_right_eq : splitChild? row19941Orientation.signs box19941_23_gram177_run0 0 0 3 11 (-125941613703815) true = box19941_23_gram177_right := by decide +kernel

private def box19941_23_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram177_left.bind (run row19941Orientation.signs 32 0x8094906292719761726184b06180213061b460b486949174817380737253605250b140b19781753184b064b0321074ba71bab6a7918487b381b380b370b3b0732153a6b153b1b671b341b731b03143b06120))).map Grid.toRows)
private def box19941_23_gram178_run0 : Option (Grid 12) := box19941_23_gram178_run0Rows.map Grid.ofRows
private theorem box19941_23_gram178_run0_eq : (box19941_23_gram177_left.bind (run row19941Orientation.signs 32 0x8094906292719761726184b06180213061b460b486949174817380737253605250b140b19781753184b064b0321074ba71bab6a7918487b381b380b370b3b0732153a6b153b1b671b341b731b03143b06120)) = box19941_23_gram178_run0 := by decide +kernel

private def box19941_23_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram178_run0.bind (run row19941Orientation.signs 9 0x8094906292719761726184b06180213061b4))).map Grid.toRows)
private def box19941_23_gram178_run32 : Option (Grid 12) := box19941_23_gram178_run32Rows.map Grid.ofRows
private theorem box19941_23_gram178_run32_eq : (box19941_23_gram178_run0.bind (run row19941Orientation.signs 9 0x8094906292719761726184b06180213061b4)) = box19941_23_gram178_run32 := by decide +kernel

private theorem box19941_23_gram178_run : box19941_23_gram177_left.bind (run row19941Orientation.signs 41 0x8094906292719761726184b06180213061b460b486949174817380737253605250b140b19781753184b064b0321074ba71bab6a7918487b381b380b370b3b0732153a6b153b1b671b341b731b03143b06120) = box19941_23_gram178_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x8094906292719761726184b06180213061b460b486949174817380737253605250b140b19781753184b064b0321074ba71bab6a7918487b381b380b370b3b0732153a6b153b1b671b341b731b03143b06120 box19941_23_gram178_run0_eq (box19941_23_gram178_run32_eq)

def box19941_23_gram178 : Tree 12 := .close 41 0x8094906292719761726184b06180213061b460b486949174817380737253605250b140b19781753184b064b0321074ba71bab6a7918487b381b380b370b3b0732153a6b153b1b671b341b731b03143b06120
private theorem box19941_23_gram178_checked : box19941_23_gram178.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram177_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram178_run (by decide +kernel)

private def box19941_23_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram177_right.bind (run row19941Orientation.signs 13 0xb6a7b671a63061206532a0516320605250b140b187b381b3b073))).map Grid.toRows)
private def box19941_23_gram179_run0 : Option (Grid 12) := box19941_23_gram179_run0Rows.map Grid.ofRows
private theorem box19941_23_gram179_run0_eq : (box19941_23_gram177_right.bind (run row19941Orientation.signs 13 0xb6a7b671a63061206532a0516320605250b140b187b381b3b073)) = box19941_23_gram179_run0 := by decide +kernel

private theorem box19941_23_gram179_run : box19941_23_gram177_right.bind (run row19941Orientation.signs 13 0xb6a7b671a63061206532a0516320605250b140b187b381b3b073) = box19941_23_gram179_run0 :=
  box19941_23_gram179_run0_eq

private def box19941_23_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram179_run0 0 0 4 11 (54507337646093) false).map Grid.toRows)
private def box19941_23_gram179_left : Option (Grid 12) := box19941_23_gram179_leftRows.map Grid.ofRows
private theorem box19941_23_gram179_left_eq : splitChild? row19941Orientation.signs box19941_23_gram179_run0 0 0 4 11 (54507337646093) false = box19941_23_gram179_left := by decide +kernel

private def box19941_23_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram179_run0 0 0 4 11 (54507337646093) true).map Grid.toRows)
private def box19941_23_gram179_right : Option (Grid 12) := box19941_23_gram179_rightRows.map Grid.ofRows
private theorem box19941_23_gram179_right_eq : splitChild? row19941Orientation.signs box19941_23_gram179_run0 0 0 4 11 (54507337646093) true = box19941_23_gram179_right := by decide +kernel

private def box19941_23_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram179_left.bind (run row19941Orientation.signs 32 0x8094906292719761918461526532726184b063b061b0b630b054506261b460b4b654653264b0b6a763756532a630637560b46532637565329781b671a3416375817380734351a05175ba71baa5b4a1b4918454b1))).map Grid.toRows)
private def box19941_23_gram180_run0 : Option (Grid 12) := box19941_23_gram180_run0Rows.map Grid.ofRows
private theorem box19941_23_gram180_run0_eq : (box19941_23_gram179_left.bind (run row19941Orientation.signs 32 0x8094906292719761918461526532726184b063b061b0b630b054506261b460b4b654653264b0b6a763756532a630637560b46532637565329781b671a3416375817380734351a05175ba71baa5b4a1b4918454b1)) = box19941_23_gram180_run0 := by decide +kernel

private def box19941_23_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram180_run0.bind (run row19941Orientation.signs 10 0x8094906292719761918461526532726184b063b0))).map Grid.toRows)
private def box19941_23_gram180_run32 : Option (Grid 12) := box19941_23_gram180_run32Rows.map Grid.ofRows
private theorem box19941_23_gram180_run32_eq : (box19941_23_gram180_run0.bind (run row19941Orientation.signs 10 0x8094906292719761918461526532726184b063b0)) = box19941_23_gram180_run32 := by decide +kernel

private theorem box19941_23_gram180_run : box19941_23_gram179_left.bind (run row19941Orientation.signs 42 0x8094906292719761918461526532726184b063b061b0b630b054506261b460b4b654653264b0b6a763756532a630637560b46532637565329781b671a3416375817380734351a05175ba71baa5b4a1b4918454b1) = box19941_23_gram180_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x8094906292719761918461526532726184b063b061b0b630b054506261b460b4b654653264b0b6a763756532a630637560b46532637565329781b671a3416375817380734351a05175ba71baa5b4a1b4918454b1 box19941_23_gram180_run0_eq (box19941_23_gram180_run32_eq)

def box19941_23_gram180 : Tree 12 := .close 42 0x8094906292719761918461526532726184b063b061b0b630b054506261b460b4b654653264b0b6a763756532a630637560b46532637565329781b671a3416375817380734351a05175ba71baa5b4a1b4918454b1
private theorem box19941_23_gram180_checked : box19941_23_gram180.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram179_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram180_run (by decide +kernel)

private def box19941_23_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram179_right.bind (run row19941Orientation.signs 32 0x908480b3b0639062b05184b063b092a08490a964b05480b3a263b063a2539062506264b192b1b6a1b25163b061b0b940b630213053103210907621b5b26561b4a0b460b49084b654b054a2635062653264b1904163b061b460b49184b6546152653264b19781a34184b063706120b6a761b460b481738073b6714351a0517031a630612071baa5b4a1b4a0b460b4918464b154b140b1))).map Grid.toRows)
private def box19941_23_gram181_run0 : Option (Grid 12) := box19941_23_gram181_run0Rows.map Grid.ofRows
private theorem box19941_23_gram181_run0_eq : (box19941_23_gram179_right.bind (run row19941Orientation.signs 32 0x908480b3b0639062b05184b063b092a08490a964b05480b3a263b063a2539062506264b192b1b6a1b25163b061b0b940b630213053103210907621b5b26561b4a0b460b49084b654b054a2635062653264b1904163b061b460b49184b6546152653264b19781a34184b063706120b6a761b460b481738073b6714351a0517031a630612071baa5b4a1b4a0b460b4918464b154b140b1)) = box19941_23_gram181_run0 := by decide +kernel

private def box19941_23_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram181_run0.bind (run row19941Orientation.signs 32 0x908480b3b0639062b05184b063b092a08490a964b05480b3a263b063a2539062506264b192b1b6a1b25163b061b0b940b630213053103210907621b5b26561b4a0b460b49084b654b054a2635062653264b1904163b0))).map Grid.toRows)
private def box19941_23_gram181_run32 : Option (Grid 12) := box19941_23_gram181_run32Rows.map Grid.ofRows
private theorem box19941_23_gram181_run32_eq : (box19941_23_gram181_run0.bind (run row19941Orientation.signs 32 0x908480b3b0639062b05184b063b092a08490a964b05480b3a263b063a2539062506264b192b1b6a1b25163b061b0b940b630213053103210907621b5b26561b4a0b460b49084b654b054a2635062653264b1904163b0)) = box19941_23_gram181_run32 := by decide +kernel

private def box19941_23_gram181_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram181_run32.bind (run row19941Orientation.signs 11 0x908480b3b0639062b05184b063b092a08490a964b054))).map Grid.toRows)
private def box19941_23_gram181_run64 : Option (Grid 12) := box19941_23_gram181_run64Rows.map Grid.ofRows
private theorem box19941_23_gram181_run64_eq : (box19941_23_gram181_run32.bind (run row19941Orientation.signs 11 0x908480b3b0639062b05184b063b092a08490a964b054)) = box19941_23_gram181_run64 := by decide +kernel

private theorem box19941_23_gram181_run : box19941_23_gram179_right.bind (run row19941Orientation.signs 75 0x908480b3b0639062b05184b063b092a08490a964b05480b3a263b063a2539062506264b192b1b6a1b25163b061b0b940b630213053103210907621b5b26561b4a0b460b49084b654b054a2635062653264b1904163b061b460b49184b6546152653264b19781a34184b063706120b6a761b460b481738073b6714351a0517031a630612071baa5b4a1b4a0b460b4918464b154b140b1) = box19941_23_gram181_run64 :=
  run_from_eq row19941Orientation.signs 32 43 0x908480b3b0639062b05184b063b092a08490a964b05480b3a263b063a2539062506264b192b1b6a1b25163b061b0b940b630213053103210907621b5b26561b4a0b460b49084b654b054a2635062653264b1904163b061b460b49184b6546152653264b19781a34184b063706120b6a761b460b481738073b6714351a0517031a630612071baa5b4a1b4a0b460b4918464b154b140b1 box19941_23_gram181_run0_eq (run_from_eq row19941Orientation.signs 32 11 0x908480b3b0639062b05184b063b092a08490a964b05480b3a263b063a2539062506264b192b1b6a1b25163b061b0b940b630213053103210907621b5b26561b4a0b460b49084b654b054a2635062653264b1904163b0 box19941_23_gram181_run32_eq (box19941_23_gram181_run64_eq))

def box19941_23_gram181 : Tree 12 := .close 75 0x908480b3b0639062b05184b063b092a08490a964b05480b3a263b063a2539062506264b192b1b6a1b25163b061b0b940b630213053103210907621b5b26561b4a0b460b49084b654b054a2635062653264b1904163b061b460b49184b6546152653264b19781a34184b063706120b6a761b460b481738073b6714351a0517031a630612071baa5b4a1b4a0b460b4918464b154b140b1
private theorem box19941_23_gram181_checked : box19941_23_gram181.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram179_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram181_run (by decide +kernel)

def box19941_23_gram179 : Tree 12 := .split 13 0xb6a7b671a63061206532a0516320605250b140b187b381b3b073 4 11 (54507337646093) box19941_23_gram180 box19941_23_gram181
private theorem box19941_23_gram179_checked : box19941_23_gram179.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram177_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram179_run box19941_23_gram179_left_eq box19941_23_gram179_right_eq box19941_23_gram180_checked box19941_23_gram181_checked

def box19941_23_gram177 : Tree 12 := .split 31 0x61b460b464b184b081736052653250b140b1b671632087b3b0736153605250b16571b341a341703143ba71baa5b4a1b4b073b65254b143b1b251b051b731 3 11 (-125941613703815) box19941_23_gram178 box19941_23_gram179
private theorem box19941_23_gram177_checked : box19941_23_gram177.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram176_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram177_run box19941_23_gram177_left_eq box19941_23_gram177_right_eq box19941_23_gram178_checked box19941_23_gram179_checked

private def box19941_23_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram176_right.bind (run row19941Orientation.signs 32 0x80949062605292b160b4918450b1b6719031403184b064b0b98043ba93b8b6a790879076b26591a4b974a9748173b0738073a65361526052653250b19781b671b251b341a341403174ba43ba71ba63b8a5b4a1b487b381b370b3b07354b143b1b671b341b731b031))).map Grid.toRows)
private def box19941_23_gram182_run0 : Option (Grid 12) := box19941_23_gram182_run0Rows.map Grid.ofRows
private theorem box19941_23_gram182_run0_eq : (box19941_23_gram176_right.bind (run row19941Orientation.signs 32 0x80949062605292b160b4918450b1b6719031403184b064b0b98043ba93b8b6a790879076b26591a4b974a9748173b0738073a65361526052653250b19781b671b251b341a341403174ba43ba71ba63b8a5b4a1b487b381b370b3b07354b143b1b671b341b731b031)) = box19941_23_gram182_run0 := by decide +kernel

private def box19941_23_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram182_run0.bind (run row19941Orientation.signs 20 0x80949062605292b160b4918450b1b6719031403184b064b0b98043ba93b8b6a790879076b26591a4))).map Grid.toRows)
private def box19941_23_gram182_run32 : Option (Grid 12) := box19941_23_gram182_run32Rows.map Grid.ofRows
private theorem box19941_23_gram182_run32_eq : (box19941_23_gram182_run0.bind (run row19941Orientation.signs 20 0x80949062605292b160b4918450b1b6719031403184b064b0b98043ba93b8b6a790879076b26591a4)) = box19941_23_gram182_run32 := by decide +kernel

private theorem box19941_23_gram182_run : box19941_23_gram176_right.bind (run row19941Orientation.signs 52 0x80949062605292b160b4918450b1b6719031403184b064b0b98043ba93b8b6a790879076b26591a4b974a9748173b0738073a65361526052653250b19781b671b251b341a341403174ba43ba71ba63b8a5b4a1b487b381b370b3b07354b143b1b671b341b731b031) = box19941_23_gram182_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x80949062605292b160b4918450b1b6719031403184b064b0b98043ba93b8b6a790879076b26591a4b974a9748173b0738073a65361526052653250b19781b671b251b341a341403174ba43ba71ba63b8a5b4a1b487b381b370b3b07354b143b1b671b341b731b031 box19941_23_gram182_run0_eq (box19941_23_gram182_run32_eq)

def box19941_23_gram182 : Tree 12 := .close 52 0x80949062605292b160b4918450b1b6719031403184b064b0b98043ba93b8b6a790879076b26591a4b974a9748173b0738073a65361526052653250b19781b671b251b341a341403174ba43ba71ba63b8a5b4a1b487b381b370b3b07354b143b1b671b341b731b031
private theorem box19941_23_gram182_checked : box19941_23_gram182.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram176_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram182_run (by decide +kernel)

def box19941_23_gram176 : Tree 12 := .split 3 0x708181b3b341 1 11 (82972851789725) box19941_23_gram177 box19941_23_gram182
private theorem box19941_23_gram176_checked : box19941_23_gram176.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram175_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram176_run box19941_23_gram176_left_eq box19941_23_gram176_right_eq box19941_23_gram177_checked box19941_23_gram182_checked

private def box19941_23_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram175_right.bind (run row19941Orientation.signs 18 0x84b0632061758173605250b140b187b3b0736571b3414351703175ba71baa5b4a1b454b1))).map Grid.toRows)
private def box19941_23_gram183_run0 : Option (Grid 12) := box19941_23_gram183_run0Rows.map Grid.ofRows
private theorem box19941_23_gram183_run0_eq : (box19941_23_gram175_right.bind (run row19941Orientation.signs 18 0x84b0632061758173605250b140b187b3b0736571b3414351703175ba71baa5b4a1b454b1)) = box19941_23_gram183_run0 := by decide +kernel

private theorem box19941_23_gram183_run : box19941_23_gram175_right.bind (run row19941Orientation.signs 18 0x84b0632061758173605250b140b187b3b0736571b3414351703175ba71baa5b4a1b454b1) = box19941_23_gram183_run0 :=
  box19941_23_gram183_run0_eq

private def box19941_23_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram183_run0 0 0 1 11 (82972851789725) false).map Grid.toRows)
private def box19941_23_gram183_left : Option (Grid 12) := box19941_23_gram183_leftRows.map Grid.ofRows
private theorem box19941_23_gram183_left_eq : splitChild? row19941Orientation.signs box19941_23_gram183_run0 0 0 1 11 (82972851789725) false = box19941_23_gram183_left := by decide +kernel

private def box19941_23_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram183_run0 0 0 1 11 (82972851789725) true).map Grid.toRows)
private def box19941_23_gram183_right : Option (Grid 12) := box19941_23_gram183_rightRows.map Grid.ofRows
private theorem box19941_23_gram183_right_eq : splitChild? row19941Orientation.signs box19941_23_gram183_run0 0 0 1 11 (82972851789725) true = box19941_23_gram183_right := by decide +kernel

private def box19941_23_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram183_left.bind (run row19941Orientation.signs 32 0x63756152653263756532b6a76375a653653263756532b341a341637060b475b164b140b1b67143517031612075ba74ba71baa5b4a1b4b073b652605254b150b1b251b731))).map Grid.toRows)
private def box19941_23_gram184_run0 : Option (Grid 12) := box19941_23_gram184_run0Rows.map Grid.ofRows
private theorem box19941_23_gram184_run0_eq : (box19941_23_gram183_left.bind (run row19941Orientation.signs 32 0x63756152653263756532b6a76375a653653263756532b341a341637060b475b164b140b1b67143517031612075ba74ba71baa5b4a1b4b073b652605254b150b1b251b731)) = box19941_23_gram184_run0 := by decide +kernel

private def box19941_23_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram184_run0.bind (run row19941Orientation.signs 2 0x63756152))).map Grid.toRows)
private def box19941_23_gram184_run32 : Option (Grid 12) := box19941_23_gram184_run32Rows.map Grid.ofRows
private theorem box19941_23_gram184_run32_eq : (box19941_23_gram184_run0.bind (run row19941Orientation.signs 2 0x63756152)) = box19941_23_gram184_run32 := by decide +kernel

private theorem box19941_23_gram184_run : box19941_23_gram183_left.bind (run row19941Orientation.signs 34 0x63756152653263756532b6a76375a653653263756532b341a341637060b475b164b140b1b67143517031612075ba74ba71baa5b4a1b4b073b652605254b150b1b251b731) = box19941_23_gram184_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x63756152653263756532b6a76375a653653263756532b341a341637060b475b164b140b1b67143517031612075ba74ba71baa5b4a1b4b073b652605254b150b1b251b731 box19941_23_gram184_run0_eq (box19941_23_gram184_run32_eq)

private def box19941_23_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram184_run32 0 0 3 11 (-128187970822172) false).map Grid.toRows)
private def box19941_23_gram184_left : Option (Grid 12) := box19941_23_gram184_leftRows.map Grid.ofRows
private theorem box19941_23_gram184_left_eq : splitChild? row19941Orientation.signs box19941_23_gram184_run32 0 0 3 11 (-128187970822172) false = box19941_23_gram184_left := by decide +kernel

private def box19941_23_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram184_run32 0 0 3 11 (-128187970822172) true).map Grid.toRows)
private def box19941_23_gram184_right : Option (Grid 12) := box19941_23_gram184_rightRows.map Grid.ofRows
private theorem box19941_23_gram184_right_eq : splitChild? row19941Orientation.signs box19941_23_gram184_run32 0 0 3 11 (-128187970822172) true = box19941_23_gram184_right := by decide +kernel

private def box19941_23_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram184_left.bind (run row19941Orientation.signs 32 0x90749062605250b140b1748197618741923193b08490b9809180b9402130321074ba60a791a690a69076a6759375906575b461b4a0b460b495a491a4a9749574a96487b381b38173b07380732153536261526052653264b150b140b19781b671b7417541b34163b02130321074bab6a7a08761b460b4a8b387b381b3b073215361526532a6b164b153b143b1b671b731b031))).map Grid.toRows)
private def box19941_23_gram185_run0 : Option (Grid 12) := box19941_23_gram185_run0Rows.map Grid.ofRows
private theorem box19941_23_gram185_run0_eq : (box19941_23_gram184_left.bind (run row19941Orientation.signs 32 0x90749062605250b140b1748197618741923193b08490b9809180b9402130321074ba60a791a690a69076a6759375906575b461b4a0b460b495a491a4a9749574a96487b381b38173b07380732153536261526052653264b150b140b19781b671b7417541b34163b02130321074bab6a7a08761b460b4a8b387b381b3b073215361526532a6b164b153b143b1b671b731b031)) = box19941_23_gram185_run0 := by decide +kernel

private def box19941_23_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram185_run0.bind (run row19941Orientation.signs 32 0x90749062605250b140b1748197618741923193b08490b9809180b9402130321074ba60a791a690a69076a6759375906575b461b4a0b460b495a491a4a9749574a96487b381b38173b0738073215353626152))).map Grid.toRows)
private def box19941_23_gram185_run32 : Option (Grid 12) := box19941_23_gram185_run32Rows.map Grid.ofRows
private theorem box19941_23_gram185_run32_eq : (box19941_23_gram185_run0.bind (run row19941Orientation.signs 32 0x90749062605250b140b1748197618741923193b08490b9809180b9402130321074ba60a791a690a69076a6759375906575b461b4a0b460b495a491a4a9749574a96487b381b38173b0738073215353626152)) = box19941_23_gram185_run32 := by decide +kernel

private def box19941_23_gram185_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram185_run32.bind (run row19941Orientation.signs 9 0x90749062605250b140b17481976187419231))).map Grid.toRows)
private def box19941_23_gram185_run64 : Option (Grid 12) := box19941_23_gram185_run64Rows.map Grid.ofRows
private theorem box19941_23_gram185_run64_eq : (box19941_23_gram185_run32.bind (run row19941Orientation.signs 9 0x90749062605250b140b17481976187419231)) = box19941_23_gram185_run64 := by decide +kernel

private theorem box19941_23_gram185_run : box19941_23_gram184_left.bind (run row19941Orientation.signs 73 0x90749062605250b140b1748197618741923193b08490b9809180b9402130321074ba60a791a690a69076a6759375906575b461b4a0b460b495a491a4a9749574a96487b381b38173b07380732153536261526052653264b150b140b19781b671b7417541b34163b02130321074bab6a7a08761b460b4a8b387b381b3b073215361526532a6b164b153b143b1b671b731b031) = box19941_23_gram185_run64 :=
  run_from_eq row19941Orientation.signs 32 41 0x90749062605250b140b1748197618741923193b08490b9809180b9402130321074ba60a791a690a69076a6759375906575b461b4a0b460b495a491a4a9749574a96487b381b38173b07380732153536261526052653264b150b140b19781b671b7417541b34163b02130321074bab6a7a08761b460b4a8b387b381b3b073215361526532a6b164b153b143b1b671b731b031 box19941_23_gram185_run0_eq (run_from_eq row19941Orientation.signs 32 9 0x90749062605250b140b1748197618741923193b08490b9809180b9402130321074ba60a791a690a69076a6759375906575b461b4a0b460b495a491a4a9749574a96487b381b38173b0738073215353626152 box19941_23_gram185_run32_eq (box19941_23_gram185_run64_eq))

def box19941_23_gram185 : Tree 12 := .close 73 0x90749062605250b140b1748197618741923193b08490b9809180b9402130321074ba60a791a690a69076a6759375906575b461b4a0b460b495a491a4a9749574a96487b381b38173b07380732153536261526052653264b150b140b19781b671b7417541b34163b02130321074bab6a7a08761b460b4a8b387b381b3b073215361526532a6b164b153b143b1b671b731b031
private theorem box19941_23_gram185_checked : box19941_23_gram185.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram184_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram185_run (by decide +kernel)

private def box19941_23_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram184_right.bind (run row19941Orientation.signs 32 0x80949062927197617261613060a761b4a0b497a491a49184a964b654a654b0545062653264b1b6a1a05184b063b061302130321021b5b26561b460b4b654b0545062653264b1b6a1637061b460b4b6546152653264b1b671637061b460b48173807361526052653264b150b140b1b671637060b487b381b3b07361526532b671))).map Grid.toRows)
private def box19941_23_gram186_run0 : Option (Grid 12) := box19941_23_gram186_run0Rows.map Grid.ofRows
private theorem box19941_23_gram186_run0_eq : (box19941_23_gram184_right.bind (run row19941Orientation.signs 32 0x80949062927197617261613060a761b4a0b497a491a49184a964b654a654b0545062653264b1b6a1a05184b063b061302130321021b5b26561b460b4b654b0545062653264b1b6a1637061b460b4b6546152653264b1b671637061b460b48173807361526052653264b150b140b1b671637060b487b381b3b07361526532b671)) = box19941_23_gram186_run0 := by decide +kernel

private def box19941_23_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram186_run0.bind (run row19941Orientation.signs 32 0x80949062927197617261613060a761b4a0b497a491a49184a964b654a654b0545062653264b1b6a1a05184b063b061302130321021b5b26561b460b4b654b054))).map Grid.toRows)
private def box19941_23_gram186_run32 : Option (Grid 12) := box19941_23_gram186_run32Rows.map Grid.ofRows
private theorem box19941_23_gram186_run32_eq : (box19941_23_gram186_run0.bind (run row19941Orientation.signs 32 0x80949062927197617261613060a761b4a0b497a491a49184a964b654a654b0545062653264b1b6a1a05184b063b061302130321021b5b26561b460b4b654b054)) = box19941_23_gram186_run32 := by decide +kernel

private theorem box19941_23_gram186_run : box19941_23_gram184_right.bind (run row19941Orientation.signs 64 0x80949062927197617261613060a761b4a0b497a491a49184a964b654a654b0545062653264b1b6a1a05184b063b061302130321021b5b26561b460b4b654b0545062653264b1b6a1637061b460b4b6546152653264b1b671637061b460b48173807361526052653264b150b140b1b671637060b487b381b3b07361526532b671) = box19941_23_gram186_run32 :=
  run_from_eq row19941Orientation.signs 32 32 0x80949062927197617261613060a761b4a0b497a491a49184a964b654a654b0545062653264b1b6a1a05184b063b061302130321021b5b26561b460b4b654b0545062653264b1b6a1637061b460b4b6546152653264b1b671637061b460b48173807361526052653264b150b140b1b671637060b487b381b3b07361526532b671 box19941_23_gram186_run0_eq (box19941_23_gram186_run32_eq)

def box19941_23_gram186 : Tree 12 := .close 64 0x80949062927197617261613060a761b4a0b497a491a49184a964b654a654b0545062653264b1b6a1a05184b063b061302130321021b5b26561b460b4b654b0545062653264b1b6a1637061b460b4b6546152653264b1b671637061b460b48173807361526052653264b150b140b1b671637060b487b381b3b07361526532b671
private theorem box19941_23_gram186_checked : box19941_23_gram186.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram184_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram186_run (by decide +kernel)

def box19941_23_gram184 : Tree 12 := .split 34 0x63756152653263756532b6a76375a653653263756532b341a341637060b475b164b140b1b67143517031612075ba74ba71baa5b4a1b4b073b652605254b150b1b251b731 3 11 (-128187970822172) box19941_23_gram185 box19941_23_gram186
private theorem box19941_23_gram184_checked : box19941_23_gram184.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram183_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram184_run box19941_23_gram184_left_eq box19941_23_gram184_right_eq box19941_23_gram185_checked box19941_23_gram186_checked

private def box19941_23_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram183_right.bind (run row19941Orientation.signs 32 0x97407430431040988094908480739062605292b150b1b2519031403184b0b9802130321090879076b26560b491a4b974a97487b370b3b073807321536052653264b143b150b19781b671b341403161802130321074ba71ba93b863b8b6a786a76175a1b49184a8b387b381b380b3b073a653215360526532a5b175b1a3b153b143b150b1b671b341b731b031))).map Grid.toRows)
private def box19941_23_gram187_run0 : Option (Grid 12) := box19941_23_gram187_run0Rows.map Grid.ofRows
private theorem box19941_23_gram187_run0_eq : (box19941_23_gram183_right.bind (run row19941Orientation.signs 32 0x97407430431040988094908480739062605292b150b1b2519031403184b0b9802130321090879076b26560b491a4b974a97487b370b3b073807321536052653264b143b150b19781b671b341403161802130321074ba71ba93b863b8b6a786a76175a1b49184a8b387b381b380b3b073a653215360526532a5b175b1a3b153b143b150b1b671b341b731b031)) = box19941_23_gram187_run0 := by decide +kernel

private def box19941_23_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram187_run0.bind (run row19941Orientation.signs 32 0x97407430431040988094908480739062605292b150b1b2519031403184b0b9802130321090879076b26560b491a4b974a97487b370b3b073807321536052653264b143b150b19781b671b341))).map Grid.toRows)
private def box19941_23_gram187_run32 : Option (Grid 12) := box19941_23_gram187_run32Rows.map Grid.ofRows
private theorem box19941_23_gram187_run32_eq : (box19941_23_gram187_run0.bind (run row19941Orientation.signs 32 0x97407430431040988094908480739062605292b150b1b2519031403184b0b9802130321090879076b26560b491a4b974a97487b370b3b073807321536052653264b143b150b19781b671b341)) = box19941_23_gram187_run32 := by decide +kernel

private def box19941_23_gram187_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram187_run32.bind (run row19941Orientation.signs 6 0x974074304310409880949084))).map Grid.toRows)
private def box19941_23_gram187_run64 : Option (Grid 12) := box19941_23_gram187_run64Rows.map Grid.ofRows
private theorem box19941_23_gram187_run64_eq : (box19941_23_gram187_run32.bind (run row19941Orientation.signs 6 0x974074304310409880949084)) = box19941_23_gram187_run64 := by decide +kernel

private theorem box19941_23_gram187_run : box19941_23_gram183_right.bind (run row19941Orientation.signs 70 0x97407430431040988094908480739062605292b150b1b2519031403184b0b9802130321090879076b26560b491a4b974a97487b370b3b073807321536052653264b143b150b19781b671b341403161802130321074ba71ba93b863b8b6a786a76175a1b49184a8b387b381b380b3b073a653215360526532a5b175b1a3b153b143b150b1b671b341b731b031) = box19941_23_gram187_run64 :=
  run_from_eq row19941Orientation.signs 32 38 0x97407430431040988094908480739062605292b150b1b2519031403184b0b9802130321090879076b26560b491a4b974a97487b370b3b073807321536052653264b143b150b19781b671b341403161802130321074ba71ba93b863b8b6a786a76175a1b49184a8b387b381b380b3b073a653215360526532a5b175b1a3b153b143b150b1b671b341b731b031 box19941_23_gram187_run0_eq (run_from_eq row19941Orientation.signs 32 6 0x97407430431040988094908480739062605292b150b1b2519031403184b0b9802130321090879076b26560b491a4b974a97487b370b3b073807321536052653264b143b150b19781b671b341 box19941_23_gram187_run32_eq (box19941_23_gram187_run64_eq))

def box19941_23_gram187 : Tree 12 := .close 70 0x97407430431040988094908480739062605292b150b1b2519031403184b0b9802130321090879076b26560b491a4b974a97487b370b3b073807321536052653264b143b150b19781b671b341403161802130321074ba71ba93b863b8b6a786a76175a1b49184a8b387b381b380b3b073a653215360526532a5b175b1a3b153b143b150b1b671b341b731b031
private theorem box19941_23_gram187_checked : box19941_23_gram187.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram183_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram187_run (by decide +kernel)

def box19941_23_gram183 : Tree 12 := .split 18 0x84b0632061758173605250b140b187b3b0736571b3414351703175ba71baa5b4a1b454b1 1 11 (82972851789725) box19941_23_gram184 box19941_23_gram187
private theorem box19941_23_gram183_checked : box19941_23_gram183.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram175_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram183_run box19941_23_gram183_left_eq box19941_23_gram183_right_eq box19941_23_gram184_checked box19941_23_gram187_checked

def box19941_23_gram175 : Tree 12 := .split 4 0x708187b381b3b341 4 11 (60200440474820) box19941_23_gram176 box19941_23_gram183
theorem box19941_23_gram175_checked : box19941_23_gram175.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram163_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram175_run box19941_23_gram175_left_eq box19941_23_gram175_right_eq box19941_23_gram176_checked box19941_23_gram183_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
