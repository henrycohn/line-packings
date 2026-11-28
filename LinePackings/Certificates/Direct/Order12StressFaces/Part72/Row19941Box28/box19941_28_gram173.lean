module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

/-! # Gram checks for row 19941 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_28_gram173_run : box19941_28_gram149_right.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram149_right :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram149_right

private def box19941_28_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram149_right 0 0 3 11 (-147234088948852) false).map Grid.toRows)
private def box19941_28_gram173_left : Option (Grid 12) := box19941_28_gram173_leftRows.map Grid.ofRows
private theorem box19941_28_gram173_left_eq : splitChild? row19941Orientation.signs box19941_28_gram149_right 0 0 3 11 (-147234088948852) false = box19941_28_gram173_left := by decide +kernel

private def box19941_28_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram149_right 0 0 3 11 (-147234088948852) true).map Grid.toRows)
private def box19941_28_gram173_right : Option (Grid 12) := box19941_28_gram173_rightRows.map Grid.ofRows
private theorem box19941_28_gram173_right_eq : splitChild? row19941Orientation.signs box19941_28_gram149_right 0 0 3 11 (-147234088948852) true = box19941_28_gram173_right := by decide +kernel

private def box19941_28_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram173_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_28_gram174_run0 : Option (Grid 12) := box19941_28_gram174_run0Rows.map Grid.ofRows
private theorem box19941_28_gram174_run0_eq : (box19941_28_gram173_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_28_gram174_run0 := by decide +kernel

private theorem box19941_28_gram174_run : box19941_28_gram173_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_28_gram174_run0 :=
  box19941_28_gram174_run0_eq

def box19941_28_gram174 : Tree 12 := .close 1 0xb031
private theorem box19941_28_gram174_checked : box19941_28_gram174.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram173_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram174_run (by decide +kernel)

private theorem box19941_28_gram175_run : box19941_28_gram173_right.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram173_right :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram173_right

private def box19941_28_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram173_right 0 0 1 11 (96415740332583) false).map Grid.toRows)
private def box19941_28_gram175_left : Option (Grid 12) := box19941_28_gram175_leftRows.map Grid.ofRows
private theorem box19941_28_gram175_left_eq : splitChild? row19941Orientation.signs box19941_28_gram173_right 0 0 1 11 (96415740332583) false = box19941_28_gram175_left := by decide +kernel

private def box19941_28_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram173_right 0 0 1 11 (96415740332583) true).map Grid.toRows)
private def box19941_28_gram175_right : Option (Grid 12) := box19941_28_gram175_rightRows.map Grid.ofRows
private theorem box19941_28_gram175_right_eq : splitChild? row19941Orientation.signs box19941_28_gram173_right 0 0 1 11 (96415740332583) true = box19941_28_gram175_right := by decide +kernel

private def box19941_28_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram175_left.bind (run row19941Orientation.signs 5 0x74bab652b251b731b031))).map Grid.toRows)
private def box19941_28_gram176_run0 : Option (Grid 12) := box19941_28_gram176_run0Rows.map Grid.ofRows
private theorem box19941_28_gram176_run0_eq : (box19941_28_gram175_left.bind (run row19941Orientation.signs 5 0x74bab652b251b731b031)) = box19941_28_gram176_run0 := by decide +kernel

private theorem box19941_28_gram176_run : box19941_28_gram175_left.bind (run row19941Orientation.signs 5 0x74bab652b251b731b031) = box19941_28_gram176_run0 :=
  box19941_28_gram176_run0_eq

private def box19941_28_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram176_run0 0 0 4 11 (96415740332583) false).map Grid.toRows)
private def box19941_28_gram176_left : Option (Grid 12) := box19941_28_gram176_leftRows.map Grid.ofRows
private theorem box19941_28_gram176_left_eq : splitChild? row19941Orientation.signs box19941_28_gram176_run0 0 0 4 11 (96415740332583) false = box19941_28_gram176_left := by decide +kernel

private def box19941_28_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram176_run0 0 0 4 11 (96415740332583) true).map Grid.toRows)
private def box19941_28_gram176_right : Option (Grid 12) := box19941_28_gram176_rightRows.map Grid.ofRows
private theorem box19941_28_gram176_right_eq : splitChild? row19941Orientation.signs box19941_28_gram176_run0 0 0 4 11 (96415740332583) true = box19941_28_gram176_right := by decide +kernel

private def box19941_28_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram176_left.bind (run row19941Orientation.signs 13 0x74bab74174bab74174ba6571b741703174ba71baa1b470b4b741))).map Grid.toRows)
private def box19941_28_gram177_run0 : Option (Grid 12) := box19941_28_gram177_run0Rows.map Grid.ofRows
private theorem box19941_28_gram177_run0_eq : (box19941_28_gram176_left.bind (run row19941Orientation.signs 13 0x74bab74174bab74174ba6571b741703174ba71baa1b470b4b741)) = box19941_28_gram177_run0 := by decide +kernel

private theorem box19941_28_gram177_run : box19941_28_gram176_left.bind (run row19941Orientation.signs 13 0x74bab74174bab74174ba6571b741703174ba71baa1b470b4b741) = box19941_28_gram177_run0 :=
  box19941_28_gram177_run0_eq

private def box19941_28_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram177_run0 0 0 3 11 (-133097810986364) false).map Grid.toRows)
private def box19941_28_gram177_left : Option (Grid 12) := box19941_28_gram177_leftRows.map Grid.ofRows
private theorem box19941_28_gram177_left_eq : splitChild? row19941Orientation.signs box19941_28_gram177_run0 0 0 3 11 (-133097810986364) false = box19941_28_gram177_left := by decide +kernel

private def box19941_28_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram177_run0 0 0 3 11 (-133097810986364) true).map Grid.toRows)
private def box19941_28_gram177_right : Option (Grid 12) := box19941_28_gram177_rightRows.map Grid.ofRows
private theorem box19941_28_gram177_right_eq : splitChild? row19941Orientation.signs box19941_28_gram177_run0 0 0 3 11 (-133097810986364) true = box19941_28_gram177_right := by decide +kernel

private def box19941_28_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram177_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_28_gram178_run0 : Option (Grid 12) := box19941_28_gram178_run0Rows.map Grid.ofRows
private theorem box19941_28_gram178_run0_eq : (box19941_28_gram177_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_28_gram178_run0 := by decide +kernel

private theorem box19941_28_gram178_run : box19941_28_gram177_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_28_gram178_run0 :=
  box19941_28_gram178_run0_eq

def box19941_28_gram178 : Tree 12 := .close 1 0xb031
private theorem box19941_28_gram178_checked : box19941_28_gram178.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram177_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram178_run (by decide +kernel)

private def box19941_28_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram177_right.bind (run row19941Orientation.signs 32 0x74bab6a761b4a6746152653264b1b671b74174ba63b8b6a761b4a6746152653264b1b671b74174ba63b8b6a7a6746152653264b1b671b74174ba63b8b6a7a6746152653264b1b671b74174ba63b8b6a7a6746152653264b1b671b74174ba63b861526532b671b74174ba63b8b671b74174bab74174ba61526532b74174bab74174ba63b8b671b74174ba81b3b073b741))).map Grid.toRows)
private def box19941_28_gram179_run0 : Option (Grid 12) := box19941_28_gram179_run0Rows.map Grid.ofRows
private theorem box19941_28_gram179_run0_eq : (box19941_28_gram177_right.bind (run row19941Orientation.signs 32 0x74bab6a761b4a6746152653264b1b671b74174ba63b8b6a761b4a6746152653264b1b671b74174ba63b8b6a7a6746152653264b1b671b74174ba63b8b6a7a6746152653264b1b671b74174ba63b8b6a7a6746152653264b1b671b74174ba63b861526532b671b74174ba63b8b671b74174bab74174ba61526532b74174bab74174ba63b8b671b74174ba81b3b073b741)) = box19941_28_gram179_run0 := by decide +kernel

private def box19941_28_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram179_run0.bind (run row19941Orientation.signs 32 0x74bab6a761b4a6746152653264b1b671b74174ba63b8b6a761b4a6746152653264b1b671b74174ba63b8b6a7a6746152653264b1b671b74174ba63b8b6a7a6746152653264b1b671b74174ba63b8b6a7))).map Grid.toRows)
private def box19941_28_gram179_run32 : Option (Grid 12) := box19941_28_gram179_run32Rows.map Grid.ofRows
private theorem box19941_28_gram179_run32_eq : (box19941_28_gram179_run0.bind (run row19941Orientation.signs 32 0x74bab6a761b4a6746152653264b1b671b74174ba63b8b6a761b4a6746152653264b1b671b74174ba63b8b6a7a6746152653264b1b671b74174ba63b8b6a7a6746152653264b1b671b74174ba63b8b6a7)) = box19941_28_gram179_run32 := by decide +kernel

private def box19941_28_gram179_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram179_run32.bind (run row19941Orientation.signs 8 0x74bab6a761b4a6746152653264b1b671))).map Grid.toRows)
private def box19941_28_gram179_run64 : Option (Grid 12) := box19941_28_gram179_run64Rows.map Grid.ofRows
private theorem box19941_28_gram179_run64_eq : (box19941_28_gram179_run32.bind (run row19941Orientation.signs 8 0x74bab6a761b4a6746152653264b1b671)) = box19941_28_gram179_run64 := by decide +kernel

private theorem box19941_28_gram179_run : box19941_28_gram177_right.bind (run row19941Orientation.signs 72 0x74bab6a761b4a6746152653264b1b671b74174ba63b8b6a761b4a6746152653264b1b671b74174ba63b8b6a7a6746152653264b1b671b74174ba63b8b6a7a6746152653264b1b671b74174ba63b8b6a7a6746152653264b1b671b74174ba63b861526532b671b74174ba63b8b671b74174bab74174ba61526532b74174bab74174ba63b8b671b74174ba81b3b073b741) = box19941_28_gram179_run64 :=
  run_from_eq row19941Orientation.signs 32 40 0x74bab6a761b4a6746152653264b1b671b74174ba63b8b6a761b4a6746152653264b1b671b74174ba63b8b6a7a6746152653264b1b671b74174ba63b8b6a7a6746152653264b1b671b74174ba63b8b6a7a6746152653264b1b671b74174ba63b861526532b671b74174ba63b8b671b74174bab74174ba61526532b74174bab74174ba63b8b671b74174ba81b3b073b741 box19941_28_gram179_run0_eq (run_from_eq row19941Orientation.signs 32 8 0x74bab6a761b4a6746152653264b1b671b74174ba63b8b6a761b4a6746152653264b1b671b74174ba63b8b6a7a6746152653264b1b671b74174ba63b8b6a7a6746152653264b1b671b74174ba63b8b6a7 box19941_28_gram179_run32_eq (box19941_28_gram179_run64_eq))

private def box19941_28_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram179_run64 0 0 1 11 (85142843986937) false).map Grid.toRows)
private def box19941_28_gram179_left : Option (Grid 12) := box19941_28_gram179_leftRows.map Grid.ofRows
private theorem box19941_28_gram179_left_eq : splitChild? row19941Orientation.signs box19941_28_gram179_run64 0 0 1 11 (85142843986937) false = box19941_28_gram179_left := by decide +kernel

private def box19941_28_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram179_run64 0 0 1 11 (85142843986937) true).map Grid.toRows)
private def box19941_28_gram179_right : Option (Grid 12) := box19941_28_gram179_rightRows.map Grid.ofRows
private theorem box19941_28_gram179_right_eq : splitChild? row19941Orientation.signs box19941_28_gram179_run64 0 0 1 11 (85142843986937) true = box19941_28_gram179_right := by decide +kernel

private def box19941_28_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram179_left.bind (run row19941Orientation.signs 32 0xa430a31043104097a096a694a09470946094a9749074906240b1b091a97192716490b9809180974072402130321074baa087429642b521b5b265609491749074a8b380739062653264b192b19081b67197617251b7417541904161b06370723074bab6a7b26561b460b4b974a674917487b38173653264b1b671a051b741703161b074ba71ba63b8a3b7b6a797b4a1b461b491a4a974a67487b3605264b154b143b150b140b1b671b251b741b031))).map Grid.toRows)
private def box19941_28_gram180_run0 : Option (Grid 12) := box19941_28_gram180_run0Rows.map Grid.ofRows
private theorem box19941_28_gram180_run0_eq : (box19941_28_gram179_left.bind (run row19941Orientation.signs 32 0xa430a31043104097a096a694a09470946094a9749074906240b1b091a97192716490b9809180974072402130321074baa087429642b521b5b265609491749074a8b380739062653264b192b19081b67197617251b7417541904161b06370723074bab6a7b26561b460b4b974a674917487b38173653264b1b671a051b741703161b074ba71ba63b8a3b7b6a797b4a1b461b491a4a974a67487b3605264b154b143b150b140b1b671b251b741b031)) = box19941_28_gram180_run0 := by decide +kernel

private def box19941_28_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram180_run0.bind (run row19941Orientation.signs 32 0xa430a31043104097a096a694a09470946094a9749074906240b1b091a97192716490b9809180974072402130321074baa087429642b521b5b265609491749074a8b380739062653264b192b19081b67197617251b7417541904161b06370723074bab6a7b26561b460b4b974a674))).map Grid.toRows)
private def box19941_28_gram180_run32 : Option (Grid 12) := box19941_28_gram180_run32Rows.map Grid.ofRows
private theorem box19941_28_gram180_run32_eq : (box19941_28_gram180_run0.bind (run row19941Orientation.signs 32 0xa430a31043104097a096a694a09470946094a9749074906240b1b091a97192716490b9809180974072402130321074baa087429642b521b5b265609491749074a8b380739062653264b192b19081b67197617251b7417541904161b06370723074bab6a7b26561b460b4b974a674)) = box19941_28_gram180_run32 := by decide +kernel

private def box19941_28_gram180_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram180_run32.bind (run row19941Orientation.signs 23 0xa430a31043104097a096a694a09470946094a9749074906240b1b091a97192716490b98091809740724021303210))).map Grid.toRows)
private def box19941_28_gram180_run64 : Option (Grid 12) := box19941_28_gram180_run64Rows.map Grid.ofRows
private theorem box19941_28_gram180_run64_eq : (box19941_28_gram180_run32.bind (run row19941Orientation.signs 23 0xa430a31043104097a096a694a09470946094a9749074906240b1b091a97192716490b98091809740724021303210)) = box19941_28_gram180_run64 := by decide +kernel

private theorem box19941_28_gram180_run : box19941_28_gram179_left.bind (run row19941Orientation.signs 87 0xa430a31043104097a096a694a09470946094a9749074906240b1b091a97192716490b9809180974072402130321074baa087429642b521b5b265609491749074a8b380739062653264b192b19081b67197617251b7417541904161b06370723074bab6a7b26561b460b4b974a674917487b38173653264b1b671a051b741703161b074ba71ba63b8a3b7b6a797b4a1b461b491a4a974a67487b3605264b154b143b150b140b1b671b251b741b031) = box19941_28_gram180_run64 :=
  run_from_eq row19941Orientation.signs 32 55 0xa430a31043104097a096a694a09470946094a9749074906240b1b091a97192716490b9809180974072402130321074baa087429642b521b5b265609491749074a8b380739062653264b192b19081b67197617251b7417541904161b06370723074bab6a7b26561b460b4b974a674917487b38173653264b1b671a051b741703161b074ba71ba63b8a3b7b6a797b4a1b461b491a4a974a67487b3605264b154b143b150b140b1b671b251b741b031 box19941_28_gram180_run0_eq (run_from_eq row19941Orientation.signs 32 23 0xa430a31043104097a096a694a09470946094a9749074906240b1b091a97192716490b9809180974072402130321074baa087429642b521b5b265609491749074a8b380739062653264b192b19081b67197617251b7417541904161b06370723074bab6a7b26561b460b4b974a674 box19941_28_gram180_run32_eq (box19941_28_gram180_run64_eq))

def box19941_28_gram180 : Tree 12 := .close 87 0xa430a31043104097a096a694a09470946094a9749074906240b1b091a97192716490b9809180974072402130321074baa087429642b521b5b265609491749074a8b380739062653264b192b19081b67197617251b7417541904161b06370723074bab6a7b26561b460b4b974a674917487b38173653264b1b671a051b741703161b074ba71ba63b8a3b7b6a797b4a1b461b491a4a974a67487b3605264b154b143b150b140b1b671b251b741b031
private theorem box19941_28_gram180_checked : box19941_28_gram180.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram179_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram180_run (by decide +kernel)

private def box19941_28_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram179_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_28_gram181_run0 : Option (Grid 12) := box19941_28_gram181_run0Rows.map Grid.ofRows
private theorem box19941_28_gram181_run0_eq : (box19941_28_gram179_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_28_gram181_run0 := by decide +kernel

private theorem box19941_28_gram181_run : box19941_28_gram179_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_28_gram181_run0 :=
  box19941_28_gram181_run0_eq

def box19941_28_gram181 : Tree 12 := .close 1 0xb031
private theorem box19941_28_gram181_checked : box19941_28_gram181.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram179_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram181_run (by decide +kernel)

def box19941_28_gram179 : Tree 12 := .split 72 0x74bab6a761b4a6746152653264b1b671b74174ba63b8b6a761b4a6746152653264b1b671b74174ba63b8b6a7a6746152653264b1b671b74174ba63b8b6a7a6746152653264b1b671b74174ba63b8b6a7a6746152653264b1b671b74174ba63b861526532b671b74174ba63b8b671b74174bab74174ba61526532b74174bab74174ba63b8b671b74174ba81b3b073b741 1 11 (85142843986937) box19941_28_gram180 box19941_28_gram181
private theorem box19941_28_gram179_checked : box19941_28_gram179.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram177_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram179_run box19941_28_gram179_left_eq box19941_28_gram179_right_eq box19941_28_gram180_checked box19941_28_gram181_checked

def box19941_28_gram177 : Tree 12 := .split 13 0x74bab74174bab74174ba6571b741703174ba71baa1b470b4b741 3 11 (-133097810986364) box19941_28_gram178 box19941_28_gram179
private theorem box19941_28_gram177_checked : box19941_28_gram177.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram176_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram177_run box19941_28_gram177_left_eq box19941_28_gram177_right_eq box19941_28_gram178_checked box19941_28_gram179_checked

private def box19941_28_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram176_right.bind (run row19941Orientation.signs 32 0x9261923161b9b6a761a7937575b4a1b491b4b974a674957491746152653264b154b1b671b471b74174ba63b8b6a76497617597b475b495a4a6746152653264b1b6716571b741754174ba71ba63b8a1b454b1b671b741))).map Grid.toRows)
private def box19941_28_gram182_run0 : Option (Grid 12) := box19941_28_gram182_run0Rows.map Grid.ofRows
private theorem box19941_28_gram182_run0_eq : (box19941_28_gram176_right.bind (run row19941Orientation.signs 32 0x9261923161b9b6a761a7937575b4a1b491b4b974a674957491746152653264b154b1b671b471b74174ba63b8b6a76497617597b475b495a4a6746152653264b1b6716571b741754174ba71ba63b8a1b454b1b671b741)) = box19941_28_gram182_run0 := by decide +kernel

private def box19941_28_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram182_run0.bind (run row19941Orientation.signs 11 0x9261923161b9b6a761a7937575b4a1b491b4b974a674))).map Grid.toRows)
private def box19941_28_gram182_run32 : Option (Grid 12) := box19941_28_gram182_run32Rows.map Grid.ofRows
private theorem box19941_28_gram182_run32_eq : (box19941_28_gram182_run0.bind (run row19941Orientation.signs 11 0x9261923161b9b6a761a7937575b4a1b491b4b974a674)) = box19941_28_gram182_run32 := by decide +kernel

private theorem box19941_28_gram182_run : box19941_28_gram176_right.bind (run row19941Orientation.signs 43 0x9261923161b9b6a761a7937575b4a1b491b4b974a674957491746152653264b154b1b671b471b74174ba63b8b6a76497617597b475b495a4a6746152653264b1b6716571b741754174ba71ba63b8a1b454b1b671b741) = box19941_28_gram182_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x9261923161b9b6a761a7937575b4a1b491b4b974a674957491746152653264b154b1b671b471b74174ba63b8b6a76497617597b475b495a4a6746152653264b1b6716571b741754174ba71ba63b8a1b454b1b671b741 box19941_28_gram182_run0_eq (box19941_28_gram182_run32_eq)

def box19941_28_gram182 : Tree 12 := .close 43 0x9261923161b9b6a761a7937575b4a1b491b4b974a674957491746152653264b154b1b671b471b74174ba63b8b6a76497617597b475b495a4a6746152653264b1b6716571b741754174ba71ba63b8a1b454b1b671b741
private theorem box19941_28_gram182_checked : box19941_28_gram182.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram176_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram182_run (by decide +kernel)

def box19941_28_gram176 : Tree 12 := .split 5 0x74bab652b251b731b031 4 11 (96415740332583) box19941_28_gram177 box19941_28_gram182
private theorem box19941_28_gram176_checked : box19941_28_gram176.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram175_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram176_run box19941_28_gram176_left_eq box19941_28_gram176_right_eq box19941_28_gram177_checked box19941_28_gram182_checked

private def box19941_28_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram175_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_28_gram183_run0 : Option (Grid 12) := box19941_28_gram183_run0Rows.map Grid.ofRows
private theorem box19941_28_gram183_run0_eq : (box19941_28_gram175_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_28_gram183_run0 := by decide +kernel

private theorem box19941_28_gram183_run : box19941_28_gram175_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_28_gram183_run0 :=
  box19941_28_gram183_run0_eq

def box19941_28_gram183 : Tree 12 := .close 1 0xb031
private theorem box19941_28_gram183_checked : box19941_28_gram183.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram175_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram183_run (by decide +kernel)

def box19941_28_gram175 : Tree 12 := .split 0 0x0 1 11 (96415740332583) box19941_28_gram176 box19941_28_gram183
private theorem box19941_28_gram175_checked : box19941_28_gram175.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram173_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram175_run box19941_28_gram175_left_eq box19941_28_gram175_right_eq box19941_28_gram176_checked box19941_28_gram183_checked

def box19941_28_gram173 : Tree 12 := .split 0 0x0 3 11 (-147234088948852) box19941_28_gram174 box19941_28_gram175
theorem box19941_28_gram173_checked : box19941_28_gram173.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram149_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram173_run box19941_28_gram173_left_eq box19941_28_gram173_right_eq box19941_28_gram174_checked box19941_28_gram175_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
